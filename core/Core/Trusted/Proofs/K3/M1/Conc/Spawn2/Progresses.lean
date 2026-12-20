module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.Progress
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Progress over machine A at `p_preempt` (assignment K3-W6): on a fair infinite run, after
  the last fault, glitch and crash, context `0` advances (its sends and spawn synchronise at
  once, its consts and its preempt are followed within two acting steps by a send, and its
  stop synchronises) and context `2` advances (its send synchronises, after at most one
  jump). Context `0` is enabled at every step until it ends; context `2` is enabled at every
  step from its spawn on until it ends, and its startedness is kept while no crash occurs,
  so fairness acts it whenever it has not ended.
-/

/-- A single step at `p_preempt` that is no crash keeps the startedness of context `2`:
    every step but a crash leaves the started field unchanged or sets it. -/
theorem pm_started2_step {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {e : Option CEv}
    (hstep : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v)
    (hstarted : u.ref.started 2 = true) (hcrash : e ≠ some (.env .crash)) :
    v.ref.started 2 = true := by
  cases hstep with
  | act _ _ _ _ _ hexec =>
    cases ‹Option Step› with
    | none => exact hstarted
    | some r =>
      cases r with
      | spawn c0 c1 d0 =>
        by_cases hb2 : c1 = 2
        · subst hb2
          rfl
        · show upd u.ref.started c1 true 2 = true
          rw [updAtOther _ _ (Ne.symm hb2)]
          exact hstarted
      | crash => cases hexec
      | _ => exact hstarted
  | env _ =>
    cases ‹Step› with
    | spawn c0 c1 d0 =>
      by_cases hb2 : c1 = 2
      · subst hb2
        rfl
      · show upd u.ref.started c1 true 2 = true
        rw [updAtOther _ _ (Ne.symm hb2)]
        exact hstarted
    | crash => exact (hcrash rfl).elim
    | _ => exact hstarted
  | spec _ _ _ _ _ _ _ => exact hstarted
  | noise _ => exact hstarted
  | glitch _ hcpu _ _ _ =>
    rw [hc] at hcpu
    cases hcpu

/-- Startedness of context `2` is kept along a crash-free stretch of an infinite run. -/
theorem pm_started2_mono {h : Hw} (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    {u0 : CSys} (hinf : IsInfRun (elaborateText p_preempt) (Decl.ofText p_preempt) h
      u0 state label)
    {b : Nat}
    (hb : (state b).ref.started 2 = true) :
    ∀ m, b ≤ m → (∀ t, b ≤ t → t < m → label t ≠ some (.env .crash)) →
      (state m).ref.started 2 = true := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    exact hb
  | succ k hk ih =>
    intro hfree
    have ih' := ih (fun t ht1 ht2 => hfree t ht1 (by omega))
    rcases hinf.2 k with hstep | ⟨-, hwait⟩
    · exact pm_started2_step hc hstep ih' (hfree k hk (Nat.lt_succ_self k))
    · rw [hwait]
      exact ih'

/-- A step that is no acting step of context `2` and no crash keeps the address of context
    `2`. -/
theorem pm_pc_preserved_two {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : PmInv u) {e : Option CEv}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 2 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 2).pc = (u.ctl 2).pc := by
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩ := hu
  have hu' : PmInv u := ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther,
    hctlInv, hspw⟩
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases pm_ctx_started hu' hstarted with rfl | rfl
    · simp only [upd, show ¬ ((2 : Ctx) = 0) from by decide, ↓reduceIte]
    · exact (hnoact _ _ _ _ _ _ rfl).elim
  | env hout =>
    rename_i r
    rcases pm_outside_class hf hu' hout with (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
    · show (afterOutside (elaborateText p_preempt) (.recv c m) u.ctl 2).pc = (u.ctl 2).pc
      simp only [afterOutside]
    · exact (hnocrash rfl).elim
    · show (afterOutside (elaborateText p_preempt) (.writeBack l) u.ctl 2).pc = (u.ctl 2).pc
      simp only [afterOutside]
    · show (afterOutside (elaborateText p_preempt) (.drainDev l) u.ctl 2).pc = (u.ctl 2).pc
      simp only [afterOutside]
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    rfl
  | noise htouches =>
    rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Progress over A at `p_preempt`: on a fair infinite run, after the last fault, glitch
    and crash, both contexts advance forever or end (context `0` by its sends, spawn and
    stop, through its consts and its preempt; context `2` by its sends, through its jump). -/
theorem k3m1_preempt_progresses {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_preempt h) (hcpu : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_preempt) (M.decl p_preempt) h (M.init p_preempt)
        state label →
      FairRun (M.code p_preempt) (M.decl p_preempt) h state label →
      M.Progresses p_preempt state label := by
  obtain ⟨hf, -⟩ := pPreempt_rowsHold_faultfree hE hrows
  intro state label hinf hfair
  rw [pPreempt_code_of hE] at hinf hfair
  rw [pm_init_of_class hE] at hinf
  intro htail n c hstarted _ _ _
  obtain ⟨N, hN⟩ := htail
  rw [pPreempt_code_of hE]
  have hinv_all : ∀ m, PmInv (state m) := by
    intro m
    induction m with
    | zero =>
      rw [hinf.1]
      exact pmInv_init
    | succ m ih =>
      rcases hinf.2 m with hstep | ⟨-, hwait⟩
      · exact (cstep_pm_class hf hcpu ih hstep).1
      · rw [hwait]
        exact ih
  set a := max n N with hadef
  have hna : n ≤ a := Nat.le_max_left n N
  have hNa : N ≤ a := Nat.le_max_right n N
  have hnocras : ∀ m, a ≤ m → label m ≠ some (.env .crash) :=
    fun m hm => (hN m (Nat.le_trans hNa hm)).2.2
  rcases pm_ctx_started (hinv_all n) hstarted with rfl | rfl
  · -- context 0
    by_cases hended0 : ∃ m, a ≤ m ∧ (state m).ref.ended 0 = true
    · obtain ⟨m, hm1, hm2⟩ := hended0
      exact ⟨m, Nat.le_trans hna hm1, Or.inr (Or.inl hm2)⟩
    · push_neg at hended0
      have hend0_all : ∀ m, a ≤ m → (state m).ref.ended 0 = false := by
        intro m hm
        cases h1 : (state m).ref.ended 0 with
        | false => rfl
        | true => exact absurd h1 (hended0 m hm)
      have henabled0 : ∀ n0, ∃ m, n0 ≤ m ∧
          Enabled (elaborateText p_preempt) (Decl.ofText p_preempt) h (state m) 0 := by
        intro n0
        exact ⟨max n0 a, Nat.le_max_left n0 a,
          pm_enabled_zero hf hcpu (hinv_all _) (hend0_all _ (Nat.le_max_right n0 a))⟩
      have hsecond : ∀ (mp p : Nat), a ≤ mp → ((state mp).ctl 0).pc = p → p = 5 ∨ p = 9 →
          ∃ m, n ≤ m ∧ (AdvancesAt (elaborateText p_preempt) (deviceCtx p_preempt)
            (M.decl p_preempt).outside state label m 0 ∨
            (state m).ref.ended 0 = true ∨
            ∃ t, n ≤ t ∧ t ≤ m ∧ label t = some (.env .crash)) := by
        intro mp p hmp hpcmp hp
        have hex2 : ∃ m, mp ≤ m ∧ ActsAt label m 0 := hfair 0 henabled0 mp
        classical
        set m2 := Nat.find hex2 with hm2def
        have hm2 : mp ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex2
        obtain ⟨r2, vv2, d2, cell2, w2, rd2, hlab2⟩ := hm2.2
        have hpc_all : ∀ k, mp ≤ k → k ≤ m2 → ((state k).ctl 0).pc = p := by
          intro k hk1 hk2
          induction k, hk1 using Nat.le_induction with
          | base => exact hpcmp
          | succ k hk1 ih =>
            have ih' := ih (by omega)
            rcases hinf.2 k with hstep | ⟨-, hwait⟩
            · have hnoact : ∀ r vv d cell w rd, label k ≠ some (.act 0 r vv d cell w rd) := by
                intro r vv d cell w rd heq
                exact Nat.find_min hex2 (by omega) ⟨hk1, ⟨r, vv, d, cell, w, rd, heq⟩⟩
              have hnocrash : label k ≠ some (.env .crash) := hnocras k (by omega)
              have hpres := pm_pc_preserved_zero hf hcpu (hinv_all k) hstep hnoact hnocrash
              rw [hpres]
              exact ih'
            · rw [hwait]
              exact ih'
        have hpc2 : ((state m2).ctl 0).pc = p := hpc_all m2 hm2.1 (Nat.le_refl m2)
        have hstep2 : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h (state m2)
            (some (.act 0 r2 vv2 d2 cell2 w2 rd2)) (state (m2 + 1)) := by
          rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
          · rwa [hlab2] at hstep
          · rw [hwait] at hlab2
            cases hlab2
        have hform2 := pm_act_form hf hcpu (hinv_all m2) hstep2 rfl
        cases hform2 with
        | inl hL =>
          cases hL.2 with
          | inl hA =>
            exfalso
            rcases hA.1 with h1 | h1 <;> rw [hpc2] at h1 <;> rcases hp with hp | hp <;> omega
          | inr hB =>
            cases hB with
            | inl hB1 =>
              have hr2 := hB1.2.1
              subst hr2
              exact ⟨m2, by omega, Or.inl (Or.inl ⟨.send 0 ⟨2, 0, 2⟩ 0 false none, vv2, d2,
                cell2, w2, rd2, hlab2, rfl, True.intro⟩)⟩
            | inr hC =>
              cases hC with
              | inl hC1 =>
                have hr2 := hC1.2.1
                subst hr2
                exact ⟨m2, by omega, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, 0⟩ 0 false none, vv2, d2,
                  cell2, w2, rd2, hlab2, rfl, True.intro⟩)⟩
              | inr hD =>
                cases hD with
                | inl hD1 =>
                  exfalso
                  have hpc1 := hD1.1
                  rw [hpc2] at hpc1
                  rcases hp with hp | hp <;> omega
                | inr hE =>
                  cases hE with
                  | inl hE1 =>
                    exfalso
                    have hpc1 := hE1.1
                    rw [hpc2] at hpc1
                    rcases hp with hp | hp <;> omega
                  | inr hF =>
                    exfalso
                    have hpc1 := hF.1
                    rw [hpc2] at hpc1
                    rcases hp with hp | hp <;> omega
        | inr hR =>
          cases hR.1
      obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 0 henabled0 a
      have hstep1 : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h (state m1)
          (some (.act 0 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
        rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
        · rwa [hlab1] at hstep
        · rw [hwait] at hlab1
          cases hlab1
      have hform1 := pm_act_form hf hcpu (hinv_all m1) hstep1 rfl
      cases hform1 with
      | inl hL =>
        cases hL.2 with
        | inl hA =>
          have hr1 := hA.2.1
          subst hr1
          have hvv1 := hA.2.2
          subst hvv1
          exact hsecond (m1 + 1) (((state m1).ctl 0).pc + 1) (by omega)
            (pm_act_const_pc hf hcpu (hinv_all m1) hstep1 hA.1)
            (by rcases hA.1 with h1 | h1 <;> omega)
        | inr hB =>
          cases hB with
          | inl hB1 =>
            have hr1 := hB1.2.1
            subst hr1
            exact ⟨m1, by omega, Or.inl (Or.inl ⟨.send 0 ⟨2, 0, 2⟩ 0 false none, vv1, d1, cell1,
              w1, rd1, hlab1, rfl, True.intro⟩)⟩
          | inr hC =>
            cases hC with
            | inl hC1 =>
              have hr1 := hC1.2.1
              subst hr1
              exact ⟨m1, by omega, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, 0⟩ 0 false none, vv1, d1,
                cell1, w1, rd1, hlab1, rfl, True.intro⟩)⟩
            | inr hD =>
              cases hD with
              | inl hD1 =>
                have hr1 := hD1.2.1
                subst hr1
                exact ⟨m1, by omega, Or.inl (Or.inl ⟨.spawn 0 2 0, vv1, d1, cell1, w1, rd1,
                  hlab1, rfl, True.intro⟩)⟩
              | inr hE =>
                cases hE with
                | inl hE1 =>
                  obtain ⟨shp1, hr1⟩ := hE1.2.1
                  subst hr1
                  have hvv1 := hE1.2.2
                  subst hvv1
                  have hpc5 : ((state (m1 + 1)).ctl 0).pc = 8 :=
                    (pm_act_preempt_pc hf hcpu (hinv_all m1) hstep1).1
                  have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 0 :=
                    hfair 0 henabled0 (m1 + 1)
                  classical
                  set m2 := Nat.find hex2 with hm2def
                  have hm2 : m1 + 1 ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex2
                  obtain ⟨r2, vv2, d2, cell2, w2, rd2, hlab2⟩ := hm2.2
                  have hpc_all : ∀ k, m1 + 1 ≤ k → k ≤ m2 → ((state k).ctl 0).pc = 8 := by
                    intro k hk1 hk2
                    induction k, hk1 using Nat.le_induction with
                    | base => exact hpc5
                    | succ k hk1 ih =>
                      have ih' := ih (by omega)
                      rcases hinf.2 k with hstep | ⟨-, hwait⟩
                      · have hnoact : ∀ r vv d cell w rd,
                            label k ≠ some (.act 0 r vv d cell w rd) := by
                          intro r vv d cell w rd heq
                          exact Nat.find_min hex2 (by omega)
                            ⟨hk1, ⟨r, vv, d, cell, w, rd, heq⟩⟩
                        have hnocrash : label k ≠ some (.env .crash) :=
                          hnocras k (by omega)
                        have hpres := pm_pc_preserved_zero hf hcpu (hinv_all k) hstep
                          hnoact hnocrash
                        rw [hpres]
                        exact ih'
                      · rw [hwait]
                        exact ih'
                  have hpc2 : ((state m2).ctl 0).pc = 8 := hpc_all m2 hm2.1 (Nat.le_refl m2)
                  have hstep2 : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h
                      (state m2) (some (.act 0 r2 vv2 d2 cell2 w2 rd2)) (state (m2 + 1)) := by
                    rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
                    · rwa [hlab2] at hstep
                    · rw [hwait] at hlab2
                      cases hlab2
                  have hform2 := pm_act_form hf hcpu (hinv_all m2) hstep2 rfl
                  cases hform2 with
                  | inl hL2 =>
                    cases hL2.2 with
                    | inl hA2 =>
                      have hpc6 : ((state (m2 + 1)).ctl 0).pc = 9 := by
                        have h6 := pm_act_const_pc hf hcpu (hinv_all m2) (by
                          have hr2 := hA2.2.1
                          subst hr2
                          have hvv2 := hA2.2.2
                          subst hvv2
                          exact hstep2) hA2.1
                        rw [hpc2] at h6
                        exact h6
                      exact hsecond (m2 + 1) 9 (by omega) hpc6 (Or.inr rfl)
                    | inr hB2 =>
                      cases hB2 with
                      | inl hB21 =>
                        exfalso
                        have hpc1 := hB21.1
                        rw [hpc2] at hpc1
                        omega
                      | inr hC2 =>
                        cases hC2 with
                        | inl hC21 =>
                          exfalso
                          have hpc1 := hC21.1
                          rw [hpc2] at hpc1
                          omega
                        | inr hD2 =>
                          cases hD2 with
                          | inl hD21 =>
                            exfalso
                            have hpc1 := hD21.1
                            rw [hpc2] at hpc1
                            omega
                          | inr hE2 =>
                            cases hE2 with
                            | inl hE21 =>
                              exfalso
                              have hpc1 := hE21.1
                              rw [hpc2] at hpc1
                              omega
                            | inr hF2 =>
                              exfalso
                              have hpc1 := hF2.1
                              rw [hpc2] at hpc1
                              omega
                  | inr hR2 =>
                    cases hR2.1
                | inr hF =>
                  obtain ⟨shp, hr1⟩ := hF.2.1
                  subst hr1
                  exact ⟨m1, by omega, Or.inl (Or.inl ⟨.endCtx 0 shp, vv1, d1, cell1, w1, rd1,
                    hlab1, rfl, True.intro⟩)⟩
      | inr hR =>
        cases hR.1
  · -- context 2
    by_cases hcrash : ∃ t, n ≤ t ∧ t < a ∧ label t = some (.env .crash)
    · obtain ⟨t, ht1, ht2, ht3⟩ := hcrash
      exact ⟨a, hna, Or.inr (Or.inr ⟨t, ht1, Nat.le_of_lt ht2, ht3⟩)⟩
    · push_neg at hcrash
      have hstarted2_a : (state a).ref.started 2 = true :=
        pm_started2_mono hcpu hinf hstarted a hna (fun t ht1 ht2 => hcrash t ht1 ht2)
      have hstarted2_all : ∀ m, a ≤ m → (state m).ref.started 2 = true :=
        fun m hm => pm_started2_mono hcpu hinf hstarted2_a m hm
          (fun t ht1 _ => hnocras t ht1)
      by_cases hended2 : ∃ m, a ≤ m ∧ (state m).ref.ended 2 = true
      · obtain ⟨m, hm1, hm2⟩ := hended2
        exact ⟨m, Nat.le_trans hna hm1, Or.inr (Or.inl hm2)⟩
      · push_neg at hended2
        have hend2_all : ∀ m, a ≤ m → (state m).ref.ended 2 = false := by
          intro m hm
          cases h1 : (state m).ref.ended 2 with
          | false => rfl
          | true => exact absurd h1 (hended2 m hm)
        have henabled2 : ∀ n0, ∃ m, n0 ≤ m ∧
            Enabled (elaborateText p_preempt) (Decl.ofText p_preempt) h (state m) 2 := by
          intro n0
          exact ⟨max n0 a, Nat.le_max_left n0 a,
            pm_enabled_two hf hcpu (hinv_all _) (hstarted2_all _ (Nat.le_max_right n0 a))
              (hend2_all _ (Nat.le_max_right n0 a))⟩
        obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 2 henabled2 a
        have hstep1 : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h (state m1)
            (some (.act 2 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
          rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
          · rwa [hlab1] at hstep
          · rw [hwait] at hlab1
            cases hlab1
        have hform1 := pm_act_form hf hcpu (hinv_all m1) hstep1 rfl
        cases hform1 with
        | inl hL => cases hL.1
        | inr hR =>
          cases hR.2 with
          | inl hS =>
            have hr1 := hS.2.1
            subst hr1
            exact ⟨m1, by omega, Or.inl (Or.inl ⟨.send 2 ⟨0, 0, 0⟩ 0 false none, vv1, d1, cell1,
              w1, rd1, hlab1, rfl, True.intro⟩)⟩
          | inr hJ =>
            have hpc8 : ((state (m1 + 1)).ctl 2).pc = 11 :=
              (pm_act_jump2_pc hf hcpu (hinv_all m1) (by
                have hr1 := hJ.2.1
                subst hr1
                have hvv1 := hJ.2.2
                subst hvv1
                exact hstep1) hJ.1).1
            have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 2 := hfair 2 henabled2 (m1 + 1)
            classical
            set m2 := Nat.find hex2 with hm2def
            have hm2 : m1 + 1 ≤ m2 ∧ ActsAt label m2 2 := Nat.find_spec hex2
            obtain ⟨r2, vv2, d2, cell2, w2, rd2, hlab2⟩ := hm2.2
            have hpc_all : ∀ k, m1 + 1 ≤ k → k ≤ m2 → ((state k).ctl 2).pc = 11 := by
              intro k hk1 hk2
              induction k, hk1 using Nat.le_induction with
              | base => exact hpc8
              | succ k hk1 ih =>
                have ih' := ih (by omega)
                rcases hinf.2 k with hstep | ⟨-, hwait⟩
                · have hnoact : ∀ r vv d cell w rd,
                      label k ≠ some (.act 2 r vv d cell w rd) := by
                    intro r vv d cell w rd heq
                    exact Nat.find_min hex2 (by omega) ⟨hk1, ⟨r, vv, d, cell, w, rd, heq⟩⟩
                  have hnocrash : label k ≠ some (.env .crash) := hnocras k (by omega)
                  have hpres := pm_pc_preserved_two hf hcpu (hinv_all k) hstep hnoact hnocrash
                  rw [hpres]
                  exact ih'
                · rw [hwait]
                  exact ih'
            have hpc2 : ((state m2).ctl 2).pc = 11 := hpc_all m2 hm2.1 (Nat.le_refl m2)
            have hstep2 : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h (state m2)
                (some (.act 2 r2 vv2 d2 cell2 w2 rd2)) (state (m2 + 1)) := by
              rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
              · rwa [hlab2] at hstep
              · rw [hwait] at hlab2
                cases hlab2
            have hform2 := pm_act_form hf hcpu (hinv_all m2) hstep2 rfl
            cases hform2 with
            | inl hL2 => cases hL2.1
            | inr hR2 =>
              cases hR2.2 with
              | inl hS2 =>
                have hr2 := hS2.2.1
                subst hr2
                exact ⟨m2, by omega, Or.inl (Or.inl ⟨.send 2 ⟨0, 0, 0⟩ 0 false none, vv2, d2,
                  cell2, w2, rd2, hlab2, rfl, True.intro⟩)⟩
              | inr hJ2 =>
                exfalso
                have hpc1 := hJ2.1
                rw [hpc2] at hpc1
                omega

end Gabbro.Core.Goal.M1
