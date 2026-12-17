module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Advance
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond0a
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond0b
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond1a
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond1b
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond2a
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond2b
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond3a
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.Cond3b

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Reachability at `p_big` up to body offset `24` (assignment K3-NV): from the start
  state, iterated acting steps reach an invariant state at every offset except `2`
  (the taken branch at offset `1` skips the division), with the instruction there.
  All addresses are relative to `pBigBase`.
-/

/-- Runs of a transition system compose: append one run to another. -/
theorem pBig_reaches_trans {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {a b c : Sys} (h1 : Reaches step a b) (h2 : Reaches step b c) :
    Reaches step a c := by
  induction h1 generalizing c with
  | refl s => exact h2
  | cons e hstep _ ih => exact Reaches.cons e hstep (ih h2)

/-- Some instruction stands at the program counter of an invariant state at body
    offset at most `109` of `p_big`. -/
theorem pBig_instr_some {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc109 : (u.ctl 0).pc ≤ pBigBase + 109) :
    ∃ i, (M.code p_big).instr (u.ctl 0).pc = some i := by
  have h1 := hu.pcRange.1
  have hm : (u.ctl 0).pc - pBigBase < 110 := by omega
  have hne : pBigS[(u.ctl 0).pc - pBigBase]? ≠ none := by
    intro hh
    rw [List.getElem?_eq_none_iff, pBigS_length] at hh
    omega
  obtain ⟨s0, hs⟩ := Option.ne_none_iff_exists.mp hne
  have hi := pBig_instr_at hM hs.symm
  rw [show pBigBase + ((u.ctl 0).pc - pBigBase) = (u.ctl 0).pc by omega] at hi
  exact ⟨_, hi⟩

/-- The start state of `p_big` stands at the base address. -/
theorem pBig_init_pc {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ((M.init p_big).ctl 0).pc = pBigBase := by
  simp only [CodeModel.init, CodeModel.initDom, codeInit, Ctl.init, pBig_entry hM]

/-- The conditions tuple of `pBig_cond_0` to `pBig_cond_3`, shared target type. -/
theorem pBig_reaches_pc {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ n, n ≤ 24 → (n < 2 ∨ 7 ≤ pBigBase + n) → ∃ u, PBigInv u ∧
      Reaches (M.step p_big h) (M.init p_big) u ∧ (u.ctl 0).pc = pBigBase + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn24 hnhyp
    have hb : pBigBase = 6 := pBigBase_eq
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨M.init p_big, pBigInv_init hM, Reaches.refl _, by
        simp only [pBig_init_pc hM, Nat.add_zero]⟩
    by_cases hn3 : pBigBase + n = 7
    · obtain ⟨u, hu, hreach, hpcu⟩ := ih 1 (by omega) (by omega) (by omega)
      obtain ⟨i, hinstr⟩ := pBig_instr_some hM hu (by omega)
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
        pBig_cond_0a hM hu (by omega)
      have hstepM : ∀ {s t : CSys} {e : Option CEv},
          CStep (M.code p_big) (M.decl p_big) h s e t → M.step p_big h s e t :=
        fun hs => hs
      obtain ⟨t, r, l', d, cell, w, hstep, hinv, -, -, hpc'⟩ :=
        pBig_act_next hM hpw hf hc hu (by omega) hinstr
          (fun k sz lb kd pu ly ex he =>
            c1 k sz lb kd pu ly ex (hinstr.trans (congrArg Option.some he)))
          (fun k st sz lb kd pu ly ex he =>
            c2 k st sz lb kd pu ly ex (hinstr.trans (congrArg Option.some he)))
          (fun k st pg lb pu he =>
            c3 k st pg lb pu (hinstr.trans (congrArg Option.some he)))
          (fun r t he => c4 r t (hinstr.trans (congrArg Option.some he)))
          (fun lk rk he => c5 lk rk (hinstr.trans (congrArg Option.some he)))
          (fun t he => c6 t (hinstr.trans (congrArg Option.some he)))
          (fun r he => c7 r (hinstr.trans (congrArg Option.some he)))
          (fun r he => c8 r (hinstr.trans (congrArg Option.some he)))
          (fun he => (c9 (hinstr.trans (congrArg Option.some he))).elim)
          (fun h1c => by
            obtain ⟨r, t, ht⟩ := c10 h1c
            exact ⟨r, t, Option.some.inj (hinstr.symm.trans ht)⟩)
      refine ⟨t, hinv, pBig_reaches_trans hreach (Reaches.cons _ (hstepM hstep) (Reaches.refl _)), ?_⟩
      have h9 := hpc'.2 hpcu
      omega
    have hpre : ∃ u, PBigInv u ∧ Reaches (M.step p_big h) (M.init p_big) u ∧
        (u.ctl 0).pc = pBigBase + (n - 1) := ih (n - 1) (by omega) (by omega) (by omega)
    obtain ⟨u, hu, hreach, hpcu⟩ := hpre
    obtain ⟨i, hinstr⟩ := pBig_instr_some hM hu (by omega)
    have hcond : (∀ k sz lb kd pu ly ex, (M.code p_big).instr (u.ctl 0).pc =
          some (.alloc k sz lb kd pu ly ex) →
        (((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
          ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512)) ∧
      (∀ k st sz lb kd pu ly ex, (M.code p_big).instr (u.ctl 0).pc =
          some (.allocS k st sz lb kd pu ly ex) →
        (((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
          ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512)) ∧
      (∀ k st pg lb pu, (M.code p_big).instr (u.ctl 0).pc =
          some (.allocP k st pg lb pu) →
        (((u.ctl 0).atJoin (M.code p_big)).reg pg = 0 ∨
          ((u.ctl 0).atJoin (M.code p_big)).reg pg = 1)) ∧
      (∀ r t, (M.code p_big).instr (u.ctl 0).pc = some (.branch r t) →
        ((u.ctl 0).atJoin (M.code p_big)).reg r ≠ 0 ∧ t = 7 ∧
          (u.ctl 0).pc = pBigBase + 1) ∧
      (∀ lk rk, (M.code p_big).instr (u.ctl 0).pc = some (.lock lk rk) →
        (u.ctl 0).pc = pBigBase + 96) ∧
      (∀ t, (M.code p_big).instr (u.ctl 0).pc ≠ some (.jump t)) ∧
      (∀ r, (M.code p_big).instr (u.ctl 0).pc ≠ some (.join r)) ∧
      (∀ r, (M.code p_big).instr (u.ctl 0).pc ≠ some (.preempt r)) ∧
      ((M.code p_big).instr (u.ctl 0).pc ≠ some .stop) ∧
      ((u.ctl 0).pc = pBigBase + 1 →
        ∃ r t, (M.code p_big).instr (u.ctl 0).pc = some (.branch r t)) := by
      by_cases hr0 : (u.ctl 0).pc ≤ pBigBase + 3
      · exact pBig_cond_0a hM hu hr0
      by_cases hr1 : (u.ctl 0).pc ≤ pBigBase + 6
      · exact pBig_cond_0b hM hu (by omega) hr1
      by_cases hr2 : (u.ctl 0).pc ≤ pBigBase + 9
      · exact pBig_cond_1a hM hu (by omega) hr2
      by_cases hr3 : (u.ctl 0).pc ≤ pBigBase + 12
      · exact pBig_cond_1b hM hu (by omega) hr3
      by_cases hr4 : (u.ctl 0).pc ≤ pBigBase + 15
      · exact pBig_cond_2a hM hu (by omega) hr4
      by_cases hr5 : (u.ctl 0).pc ≤ pBigBase + 18
      · exact pBig_cond_2b hM hu (by omega) hr5
      by_cases hr6 : (u.ctl 0).pc ≤ pBigBase + 21
      · exact pBig_cond_3a hM hu (by omega) hr6
      · exact pBig_cond_3b hM hu (by omega) (by omega)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hcond
    have hstepM : ∀ {s t : CSys} {e : Option CEv},
        CStep (M.code p_big) (M.decl p_big) h s e t → M.step p_big h s e t :=
      fun hs => hs
    obtain ⟨t, r, l', d, cell, w, hstep, hinv, -, -, hpc'⟩ :=
      pBig_act_next hM hpw hf hc hu (by omega) hinstr
        (fun k sz lb kd pu ly ex he =>
          c1 k sz lb kd pu ly ex (hinstr.trans (congrArg Option.some he)))
        (fun k st sz lb kd pu ly ex he =>
          c2 k st sz lb kd pu ly ex (hinstr.trans (congrArg Option.some he)))
        (fun k st pg lb pu he =>
          c3 k st pg lb pu (hinstr.trans (congrArg Option.some he)))
        (fun r t he => c4 r t (hinstr.trans (congrArg Option.some he)))
        (fun lk rk he => c5 lk rk (hinstr.trans (congrArg Option.some he)))
        (fun t he => c6 t (hinstr.trans (congrArg Option.some he)))
        (fun r he => c7 r (hinstr.trans (congrArg Option.some he)))
        (fun r he => c8 r (hinstr.trans (congrArg Option.some he)))
        (fun he => (c9 (hinstr.trans (congrArg Option.some he))).elim)
        (fun h1c => by
          obtain ⟨r, t, ht⟩ := c10 h1c
          exact ⟨r, t, Option.some.inj (hinstr.symm.trans ht)⟩)
    refine ⟨t, hinv, pBig_reaches_trans hreach (Reaches.cons _ (hstepM hstep) (Reaches.refl _)), ?_⟩
    have hpc1 : (u.ctl 0).pc ≠ pBigBase + 1 := by omega
    have := hpc'.1 hpc1
    omega

end Gabbro.Core.Goal.M1
