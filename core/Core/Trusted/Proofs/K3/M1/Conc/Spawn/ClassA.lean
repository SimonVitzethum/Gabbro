module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Machine-A step classification at `p_spawnjoin` (assignment K3-W6): from an `SjInv` state, a step
  of `CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h` under fault-free hardware
  keeps the invariant, its event is a classified event (`SjEvForm`), and the steps it emits are
  allowed (`SjAllowedStep`). The register part of the invariant is preserved by the three control
  shapes the program's instructions produce (`next`, a jump target, and context `1`'s stop).
-/

/-- In an invariant state at address `4`, context `0`'s register `0` is `0`; elsewhere it is `1`. -/
theorem sj_reg_zero {u : CSys} (hu : SjInv u) :
    (u.ctl 0).reg 0 = if (u.ctl 0).pc = 4 then 0 else 1 := by
  have h := (hu.2.2.2.2.2.2.2 0 0).1
  rw [h]
  by_cases hcond : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧ (u.ctl 0).pc ≠ 4
  · have h1 : ¬ (u.ctl 0).pc = 4 := hcond.2.2
    rw [if_pos hcond, if_neg h1]
  · have h1 : (u.ctl 0).pc = 4 := by
      by_contra hcon
      exact hcond ⟨rfl, rfl, hcon⟩
    rw [if_neg hcond, if_pos h1]

/-- The register part of the invariant after a `next` step of context `0` from an address other
    than `4`: the successor stands at an address other than `4`, so register `0` of context `0`
    still holds `1` exactly when the register is `0`. -/
theorem sjRegs_next {u : CSys} (hu : SjInv u) (hold : (u.ctl 0).pc ≠ 4) :
    ∀ c r, ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4
        then 1 else 0) ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).lab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).rel r = false ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).cap r = noCap ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).msg r = none ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).capLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).msgLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).taken r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).ctl = [] := by
  obtain ⟨-, hpcDisj, -, -, -, -, -, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpcnext : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next.pc ≠ 4 := by
    have hdisj := hpcDisj
    show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 ≠ 4
    rw [haj.1]
    rcases hdisj with h | h | h | h | h | h | h | h | h <;> omega
  have hctl0pc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4 := by
    rw [updAtSelf]
    exact hpcnext
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    have holdr := hctlInv 0 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4
          then 1 else 0)
      rw [haj.2.1 r, holdr.1]
      by_cases hr0 : r = 0
      · subst hr0
        have hcond1 : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧ (u.ctl 0).pc ≠ 4 := ⟨rfl, rfl, hold⟩
        have hcond2 : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧
            ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4 :=
          ⟨rfl, rfl, hctl0pc⟩
        rw [if_pos hcond1, if_pos hcond2]
      · have hcond1 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) :=
          fun hh => hr0 hh.2.1
        have hcond2 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond1, if_neg hcond2]
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab r = 0
      rw [haj.2.2.1 r]
      exact holdr.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel r = false
      rw [haj.2.2.2.1 r]
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).cap r = noCap
      rw [haj.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctl = []
      exact haj.2.2.2.2.2.2
  · have hne : c ≠ 0 := hc0
    rw [updAtOther _ _ hne]
    have hcond : ¬ (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4) :=
      fun hh => hne hh.1
    refine ⟨?_, (hctlInv c r).2⟩
    rw [if_neg hcond]
    have hregold := (hctlInv c r).1
    rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) from fun hh => hc0 hh.1)] at hregold
    exact hregold

/-- The register part of the invariant after a jump of context `0` to an address other than `4`. -/
theorem sjRegs_jump {u : CSys} (hu : SjInv u) {t : Nat} (ht : t ≠ 4)
    (hold : (u.ctl 0).pc ≠ 4) :
    ∀ c r, (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) 0).pc ≠ 4 then 1 else 0) ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).lab r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).rel r = false ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).cap r = noCap ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).msg r = none ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).capLab r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).msgLab r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).taken r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).ctl = [] := by
  obtain ⟨-, hpcDisj, -, -, -, -, -, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    have holdr := hctlInv 0 r
    have hpcnew : (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
        with pc := t }) 0).pc ≠ 4 := by
      rw [updAtSelf]
      exact ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) 0).pc ≠ 4
          then 1 else 0)
      rw [haj.2.1 r, holdr.1]
      by_cases hr0 : r = 0
      · subst hr0
        have hcond2 : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧
            (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) 0).pc ≠ 4 :=
          ⟨rfl, rfl, hpcnew⟩
        rw [if_pos hcond2]
        have hcond1 : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧ (u.ctl 0).pc ≠ 4 :=
          ⟨rfl, rfl, hold⟩
        rw [if_pos hcond1]
      · have hcond1 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) :=
          fun hh => hr0 hh.2.1
        have hcond2 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) 0).pc ≠ 4) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond1, if_neg hcond2]
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab r = 0
      rw [haj.2.2.1 r]
      exact holdr.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel r = false
      rw [haj.2.2.2.1 r]
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).cap r = noCap
      rw [haj.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctl = []
      exact haj.2.2.2.2.2.2
  · have hne : c ≠ 0 := hc0
    rw [updAtOther _ _ hne]
    have hcond : ¬ (c = 0 ∧ r = 0 ∧
        (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) 0).pc ≠ 4) :=
      fun hh => hne hh.1
    refine ⟨?_, (hctlInv c r).2⟩
    rw [if_neg hcond]
    have hregold := (hctlInv c r).1
    rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) from fun hh => hc0 hh.1)] at hregold
    exact hregold

/-- The register part of the invariant after context `1`'s stop: only context `1`'s control is
    replaced by its join-closed self, which agrees on every field. -/
theorem sjRegs_stop {u : CSys} (hu : SjInv u) :
    ∀ c r, (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc ≠ 4 then 1 else 0) ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).lab r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).rel r = false ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).cap r = noCap ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).msg r = none ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).capLab r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).msgLab r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).taken r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctlInv⟩ := hu
  have haj1 := ctl_atJoin_fields (hctlInv 1 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpc0eq : (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtOther _ _ (show (0 : Ctx) ≠ 1 from Nat.zero_ne_one)]
  intro c r
  by_cases hc1 : c = 1
  · subst hc1
    have holdr := hctlInv 1 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).reg r =
        (if (1 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc ≠ 4
          then 1 else 0)
      have hcond : ¬ ((1 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc ≠ 4) := by
        intro hh
        exact absurd hh.1 Nat.one_ne_zero
      rw [if_neg hcond]
      rw [haj1.2.1 r]
      have hold1 := holdr.1
      have hcond' : ¬ ((1 : Ctx) = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) := by
        intro hh
        exact absurd hh.1 Nat.one_ne_zero
      rw [if_neg hcond'] at hold1
      exact hold1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).lab r = 0
      rw [haj1.2.2.1 r]
      exact holdr.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).rel r = false
      rw [haj1.2.2.2.1 r]
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).cap r = noCap
      rw [haj1.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).ctl = []
      exact haj1.2.2.2.2.2.2
  · rw [updAtOther _ _ hc1]
    have hcond : (c = 0 ∧ r = 0 ∧
        (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc ≠ 4) ↔
        (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) := by
      rw [hpc0eq]
    simp only [hcond]
    exact hctlInv c r

/-- An outside step at `p_spawnjoin` is a receive for context `0` or `1`, a crash, or a
    write-back. -/
theorem sj_outside_class {h : Hw} (hf : h.faults = false) (hstable : h.stableHw = true) {u : CSys} (hu : SjInv u) {r : Step}
    (hOut : OutsideStep (Decl.ofText p_spawnjoin) h h.confined h.faults h.crashes u.ref r) :
    (∃ c m, r = .recv c m ∧ (c = 0 ∨ c = 1) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    ∃ l, r = .writeBack l := by
  have hout : ∀ c, (Decl.ofText p_spawnjoin).outside c = false := pSpawnJoin_declAt.1
  have hq : ∀ q, (Decl.ofText p_spawnjoin).qlabel q = 0 := pSpawnJoin_declAt.2.1
  cases r <;> simp only [OutsideStep, hout, hf, hstable, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · exact sj_ctx_started hu hOut.1
    · have hl := hOut.2.1
      rw [hq] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨-, c1, v1, hp, -⟩ := hOut
    rw [hu.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
    cases hp
  · have hd0 : (Decl.ofText p_spawnjoin).device _ = false := by
      show (declLines p_spawnjoin).any (fun l => match l with | .device _ c' _ => c' == _ | _ => false) = false
      rw [pSpawnJoin_text.1]
      rfl
    rw [hd0] at hOut
    cases hOut.1

/-- The register part of the invariant after the `const` of context `0` at address `1`: register
    `0` becomes `1` with label `0` (the control label under the invariant), at address `2`. -/
theorem sjRegs_const {u : CSys} (hu : SjInv u) (hpc : (u.ctl 0).pc = 4) :
    ∀ c r, ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0
          (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
            ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4
        then 1 else 0) ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).lab r = 0 ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).rel r = false ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).cap r = noCap ∧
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
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hctlLabA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hpcnew : (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
      ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next.pc = 5 := by
    show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 5
    rw [haj.1, hpc]
  have hmod1 : 1 % 2 ^ 64 = 1 := by omega
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    have holdr := hctlInv 0 r
    have hpc0new : ((upd u.ctl 0
        (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4 := by
      rw [updAtSelf, hpcnew]
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).reg r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 0
            (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
              ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4
          then 1 else 0)
      by_cases hr0 : r = 0
      · subst hr0
        have hcond : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧
            ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
                ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4 :=
          ⟨rfl, rfl, hpc0new⟩
        rw [if_pos hcond]
        show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 (1 % 2 ^ 64) 0 = 1
        rw [updAtSelf, hmod1]
      · have hcond : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
                ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond]
        show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 (1 % 2 ^ 64) r = 0
        rw [updAtOther _ _ hr0, haj.2.1 r]
        have hold0 := holdr.1
        have hcond' : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond'] at hold0
        exact hold0
    · rw [updAtSelf]
      show (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).lab r = 0
      by_cases hr0 : r = 0
      · subst hr0
        show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab 0 = 0
        rw [updAtSelf, hctlLabA]
      · show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab r = 0
        rw [updAtOther _ _ hr0, haj.2.2.1 r]
        exact holdr.2.1
    · rw [updAtSelf]
      show (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).rel r = false
      show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 false r = false
      by_cases hr0 : r = 0
      · subst hr0
        rw [updAtSelf]
      · rw [updAtOther _ _ hr0]
        exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).cap r = noCap
      rw [haj.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctl = []
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    have hcond : ¬ (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0
          (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
            ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4) :=
      fun hh => hc0 hh.1
    refine ⟨?_, (hctlInv c r).2⟩
    rw [if_neg hcond]
    have hregold := (hctlInv c r).1
    rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4) from fun hh => hc0 hh.1)] at hregold
    exact hregold

/-- The invariant after a crash: the reference state restarts and every control is at its entry. -/
theorem sjInv_after_crash {u : CSys} (hu : SjInv u) :
    SjInv (⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_spawnjoin), u.uarch,
      u.timeline⟩ : CSys) := by
  refine ⟨sjRefInv_crash hu.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Or.inl ?_
    show (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4
    simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
  · intro _
    show decide ((1 : Ctx) = 0) = false
    rfl
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4 := by
      simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4 := by
      simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h | h | h | h <;> omega
  · show (Ctl.init (elaborateText p_spawnjoin) 1).pc = 11
    simp only [Ctl.init, pSpawnJoin_entry_all, ↓reduceIte]
  · intro c hc
    show (Ctl.init (elaborateText p_spawnjoin) c).pc = 4
    simp only [Ctl.init, pSpawnJoin_entry_all, hc.2, ↓reduceIte]
  · intro c r
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show (0 : Nat) = (if c = 0 ∧ r = 0 ∧
      (Ctl.init (elaborateText p_spawnjoin) 0).pc ≠ 4 then 1 else 0)
    by_cases hcond : c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_spawnjoin) 0).pc ≠ 4
    · exfalso
      apply hcond.2.2
      simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    · rw [if_neg hcond]

end Gabbro.Core.Goal.M1
