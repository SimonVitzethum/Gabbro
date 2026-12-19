module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Progress
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Progress over machine A at `p_spawnjoin` (assignment K3-W6): on a fair infinite run, after the
  last fault, glitch and crash, context `0` advances (a send or the spawn, or a control-only
  step whose next act is a send, or the join whose next act is a send) and context `1` advances
  (its stop). Context `0` is enabled at infinitely many steps: away from the join address it is
  enabled outright, at the join address it is enabled once context `1` has ended, and if it has
  not ended, context `1` is enabled at every step from `max n N` on (its startedness is kept
  while no crash occurs), so fairness acts it and ends it.
-/

/-- A single step at `p_spawnjoin` that is no crash keeps the startedness of context `1`:
    every step but a crash leaves the started field unchanged or sets it. -/
theorem sj_started1_step {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {e : Option CEv}
    (hstep : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v)
    (hstarted : u.ref.started 1 = true) (hcrash : e ≠ some (.env .crash)) :
    v.ref.started 1 = true := by
  cases hstep with
  | act _ _ _ _ _ hexec =>
    cases ‹Option Step› with
    | none => exact hstarted
    | some r =>
      cases r with
      | spawn c0 c1 d0 =>
        by_cases hb1 : c1 = 1
        · subst hb1
          rfl
        · show upd u.ref.started c1 true 1 = true
          rw [updAtOther _ _ (Ne.symm hb1)]
          exact hstarted
      | crash => cases hexec
      | _ => exact hstarted
  | env _ =>
    cases ‹Step› with
    | spawn c0 c1 d0 =>
      by_cases hb1 : c1 = 1
      · subst hb1
        rfl
      · show upd u.ref.started c1 true 1 = true
        rw [updAtOther _ _ (Ne.symm hb1)]
        exact hstarted
    | crash => exact (hcrash rfl).elim
    | _ => exact hstarted
  | spec _ _ _ _ _ _ _ => exact hstarted
  | noise _ => exact hstarted
  | glitch _ hcpu _ _ _ =>
    rw [hc] at hcpu
    cases hcpu

/-- Startedness of context `1` is kept along a crash-free stretch of an infinite run. -/
theorem sj_started1_mono {h : Hw} (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    {u0 : CSys} (hinf : IsInfRun (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h
      u0 state label)
    {b : Nat}
    (hb : (state b).ref.started 1 = true) :
    ∀ m, b ≤ m → (∀ t, b ≤ t → t < m → label t ≠ some (.env .crash)) →
      (state m).ref.started 1 = true := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    exact hb
  | succ k hk ih =>
    intro hfree
    have ih' := ih (fun t ht1 ht2 => hfree t ht1 (by omega))
    rcases hinf.2 k with hstep | ⟨-, hwait⟩
    · exact sj_started1_step hc hstep ih' (hfree k hk (Nat.lt_succ_self k))
    · rw [hwait]
      exact ih'

/-- A join step of context `0` at `p_spawnjoin` requires context `1` to have ended. -/
theorem sj_join_ended {h : Hw} {u v : CSys} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u) (hpc : (u.ctl 0).pc = 8)
    (hstep : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 (some (.join 0 1)) vv d cell w rd)) v) :
    u.ref.ended 1 = true := by
  cases hstep with
  | act _ _ _ _ hinstr hexec =>
    rw [hpc, pSpawnJoin_instr] at hinstr
    simp only [show ¬ ((8 : Nat) = 4) by omega, show ¬ ((8 : Nat) = 5) by omega,
      show ¬ ((8 : Nat) = 6) by omega, show ¬ ((8 : Nat) = 7) by omega,
      ↓reduceIte, Option.some.injEq] at hinstr
    subst hinstr
    have hpcne : (u.ctl 0).pc ≠ 4 := by rw [hpc]; omega
    have haj := ctl_atJoin_fields (hu.2.2.2.2.2.2.2 0 0).2.2.2.2.2.2.2.2
      (elaborateText p_spawnjoin)
    have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
      have hreg := sj_reg_zero hu
      rw [if_neg hpcne] at hreg
      exact (haj.2.1 0).trans hreg
    rw [← hregA] at hexec
    cases hexec with
    | join r hj =>
      rw [hregA] at hj
      exact hj

/-- An ending step of context `1` at `p_spawnjoin` marks context `1` as ended. -/
theorem sj_ended1_after_endctx {h : Hw} {u v : CSys} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (hstep : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 1 (some (.endCtx 1 shp)) vv d cell w rd)) v) :
    v.ref.ended 1 = true := by
  cases hstep with
  | act _ _ _ _ _ hexec =>
    cases hexec
    show upd u.ref.ended 1 true 1 = true
    rw [updAtSelf]

/-- Progress over A at `p_spawnjoin`: on a fair infinite run, after the last fault, glitch
    and crash, both contexts advance forever (context `0` by sends and spawns, context `1` by
    its end, after which context `0` still advances by its tail loop). -/
theorem k3m1_spawnjoin_progresses {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_spawnjoin h) (hcpu : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code p_spawnjoin) (M.decl p_spawnjoin) h (M.init p_spawnjoin)
        state label →
      FairRun (M.code p_spawnjoin) (M.decl p_spawnjoin) h state label →
      M.Progresses p_spawnjoin state label := by
  obtain ⟨hf, -⟩ := pSpawnJoin_rowsHold_faultfree hE hrows
  intro state label hinf hfair
  rw [pSpawnJoin_code_of hE] at hinf hfair
  rw [sj_init_of hE] at hinf
  intro htail n c hstarted _ _ _
  obtain ⟨N, hN⟩ := htail
  rw [pSpawnJoin_code_of hE]
  have hinv_all : ∀ m, SjInv (state m) := by
    intro m
    induction m with
    | zero =>
      rw [hinf.1]
      exact sjInv_init
    | succ m ih =>
      rcases hinf.2 m with hstep | ⟨-, hwait⟩
      · exact (cstep_sj_class hf hcpu ih hstep).1
      · rw [hwait]
        exact ih
  set a := max n N with hadef
  have hna : n ≤ a := Nat.le_max_left n N
  have hNa : N ≤ a := Nat.le_max_right n N
  have hnocras : ∀ m, a ≤ m → label m ≠ some (.env .crash) :=
    fun m hm => (hN m (Nat.le_trans hNa hm)).2.2
  rcases sj_ctx_started (hinv_all n) hstarted with rfl | rfl
  · -- context 0
    have henabled0 : ∀ n0, ∃ m, n0 ≤ m ∧
        Enabled (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m) 0 := by
      intro n0
      by_cases hended : ∃ m, max n0 a ≤ m ∧ (state m).ref.ended 1 = true
      · obtain ⟨m, hm1, hm2⟩ := hended
        refine ⟨m, Nat.le_trans (Nat.le_max_left n0 a) hm1, ?_⟩
        by_cases hpc5 : ((state m).ctl 0).pc = 8
        · obtain ⟨d, cell, w, v, hstep, -, -⟩ := join_step_sj hf hcpu (hinv_all m) hpc5 hm2
          exact ⟨some (.join 0 1), true, d, cell, w, false, v, hstep⟩
        · exact sj_enabled_zero hf hcpu (hinv_all m) hpc5
      · push_neg at hended
        by_cases hpc5 : ((state (max n0 a)).ctl 0).pc = 8
        · exfalso
          have hpres : ∀ k, ((state (max n0 a + k)).ctl 0).pc = 8 ∧
              (state (max n0 a + k)).ref.ended 1 = false := by
            intro k
            induction k with
            | zero =>
              refine ⟨by simpa only [Nat.add_zero] using hpc5, ?_⟩
              have hne := hended (max n0 a) (Nat.le_refl _)
              cases h1 : (state (max n0 a)).ref.ended 1 with
              | false => rfl
              | true => exact absurd h1 hne
            | succ k ih =>
              obtain ⟨ihpc, ihend⟩ := ih
              set m := max n0 a + k with hmdef
              have hmge : a ≤ m := by omega
              have hmge' : max n0 a ≤ m := by omega
              have hpc_next : ((state (m + 1)).ctl 0).pc = 8 := by
                by_cases hact0 : ∃ r vv d cell w rd, label m = some (.act 0 r vv d cell w rd)
                · obtain ⟨r, vv, d, cell, w, rd, hlab⟩ := hact0
                  exfalso
                  have hstepm : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h
                      (state m) (some (.act 0 r vv d cell w rd)) (state (m + 1)) := by
                    rcases hinf.2 m with hstep | ⟨hwait, -⟩
                    · rwa [hlab] at hstep
                    · rw [hwait] at hlab
                      cases hlab
                  have hform := sj_act_form hf hcpu (hinv_all m) hstepm rfl
                  cases hform with
                  | inl hL =>
                    cases hL.2 with
                    | inl hA =>
                      have hpc1 := hA.1
                      rw [ihpc] at hpc1
                      omega
                    | inr hB =>
                      cases hB with
                      | inl hB1 =>
                        have hpc1 := hB1.1
                        rw [ihpc] at hpc1
                        omega
                      | inr hC =>
                        cases hC with
                        | inl hC1 =>
                          have hpc1 := hC1.1
                          rw [ihpc] at hpc1
                          omega
                        | inr hD =>
                          have hr := hD.2.1
                          subst hr
                          have hended1 := sj_join_ended (hinv_all m) ihpc hstepm
                          rw [ihend] at hended1
                          cases hended1
                  | inr hR =>
                    cases hR.1
                · have hnoact : ∀ r vv d cell w rd, label m ≠ some (.act 0 r vv d cell w rd) :=
                    fun r vv d cell w rd heq => hact0 ⟨r, vv, d, cell, w, rd, heq⟩
                  rcases hinf.2 m with hstep | ⟨-, hstate⟩
                  · have hpres := sj_pc_preserved_zero hf hcpu (hinv_all m) hstep hnoact
                      (hnocras m hmge)
                    rw [hpres]
                    exact ihpc
                  · rw [hstate]
                    exact ihpc
              have hend_next : (state (m + 1)).ref.ended 1 = false := by
                cases h1 : (state (m + 1)).ref.ended 1 with
                | false => rfl
                | true => exact absurd h1 (hended (m + 1) (by omega))
              exact ⟨hpc_next, hend_next⟩
          have henabled1 : ∀ n0, ∃ m, n0 ≤ m ∧
              Enabled (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m) 1 := by
            intro n0'
            refine ⟨max n0' (max n0 a), Nat.le_max_left n0' _, ?_⟩
            have hmge : max n0 a ≤ max n0' (max n0 a) := Nat.le_max_right _ _
            have hpres0 := hpres (max n0' (max n0 a) - max n0 a)
            rw [Nat.add_sub_cancel' hmge] at hpres0
            exact sj_enabled_one hf hcpu (hinv_all _) ((hinv_all _).2.2.2.2.1
              (Or.inr (Or.inl hpres0.1))) hpres0.2
          obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 1 henabled1 (max n0 a)
          have hstep1 : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m1)
              (some (.act 1 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
            rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
            · rwa [hlab1] at hstep
            · rw [hwait] at hlab1
              cases hlab1
          have hform := sj_act_form hf hcpu (hinv_all m1) hstep1 rfl
          cases hform with
          | inl hL => cases hL.1
          | inr hR =>
            obtain ⟨shp, hr1⟩ := hR.2.2.1
            subst hr1
            exact hended (m1 + 1) (by omega) (sj_ended1_after_endctx hstep1)
        · exact ⟨max n0 a, Nat.le_max_left n0 a,
            sj_enabled_zero hf hcpu (hinv_all _) hpc5⟩
    obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 0 henabled0 a
    have hstep1 : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m1)
        (some (.act 0 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
      rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
      · rwa [hlab1] at hstep
      · rw [hwait] at hlab1
        cases hlab1
    have hsecond : ∀ p : Nat, ((state (m1 + 1)).ctl 0).pc = p → p = 5 ∨ p = 9 ∨ p = 12 →
        ∃ m, n ≤ m ∧ (AdvancesAt (elaborateText p_spawnjoin) (deviceCtx p_spawnjoin)
          (M.decl p_spawnjoin).outside state label m 0 ∨
          (state m).ref.ended 0 = true ∨
          ∃ t, n ≤ t ∧ t ≤ m ∧ label t = some (.env .crash)) := by
      intro p hpcnext hp
      have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 0 := hfair 0 henabled0 (m1 + 1)
      classical
      set m2 := Nat.find hex2 with hm2def
      have hm2 : m1 + 1 ≤ m2 ∧ ActsAt label m2 0 := Nat.find_spec hex2
      obtain ⟨r2, vv2, d2, cell2, w2, rd2, hlab2⟩ := hm2.2
      have hpc_all : ∀ k, m1 + 1 ≤ k → k ≤ m2 → ((state k).ctl 0).pc = p := by
        intro k hk1 hk2
        induction k, hk1 using Nat.le_induction with
        | base => exact hpcnext
        | succ k hk1 ih =>
          have ih' := ih (by omega)
          rcases hinf.2 k with hstep | ⟨-, hwait⟩
          · have hnoact : ∀ r vv d cell w rd, label k ≠ some (.act 0 r vv d cell w rd) := by
              intro r vv d cell w rd heq
              exact Nat.find_min hex2 (by omega) ⟨hk1, ⟨r, vv, d, cell, w, rd, heq⟩⟩
            have hnocrash : label k ≠ some (.env .crash) := hnocras k (by omega)
            have hpres := sj_pc_preserved_zero hf hcpu (hinv_all k) hstep hnoact hnocrash
            rw [hpres]
            exact ih'
          · rw [hwait]
            exact ih'
      have hpc2 : ((state m2).ctl 0).pc = p := hpc_all m2 hm2.1 (Nat.le_refl m2)
      have hstep2 : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m2)
          (some (.act 0 r2 vv2 d2 cell2 w2 rd2)) (state (m2 + 1)) := by
        rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
        · rwa [hlab2] at hstep
        · rw [hwait] at hlab2
          cases hlab2
      have hform2 := sj_act_form hf hcpu (hinv_all m2) hstep2 rfl
      cases hform2 with
      | inl hL =>
        cases hL.2 with
        | inl hA =>
          exfalso
          have hpc1 := hA.1
          rw [hpc2] at hpc1
          omega
        | inr hB =>
          cases hB with
          | inl hB1 =>
            have hr2 := hB1.2.1
            subst hr2
            exact ⟨m2, by omega, Or.inl (Or.inl ⟨.send 0 ⟨1, 0, 1⟩ 0 false none, vv2, d2,
              cell2, w2, rd2, hlab2, rfl, True.intro⟩)⟩
          | inr hC =>
            cases hC with
            | inl hC1 =>
              exfalso
              have hpc1 := hC1.1
              rw [hpc2] at hpc1
              omega
            | inr hD =>
              exfalso
              have hpc1 := hD.1
              rw [hpc2] at hpc1
              omega
      | inr hR =>
        cases hR.1
    have hform1 := sj_act_form hf hcpu (hinv_all m1) hstep1 rfl
    cases hform1 with
    | inl hL =>
      cases hL.2 with
      | inl hA =>
        have hpc1 := hA.1
        have hr1 := hA.2.1
        have hvv1 := hA.2.2
        cases hpc1 with
        | inl h1 =>
          subst hr1
          subst hvv1
          exact hsecond 5 (sj_act_const_pc hf hcpu (hinv_all m1) hstep1 h1) (Or.inl rfl)
        | inr hpc1' =>
          cases hpc1' with
          | inl h1 =>
            subst hr1
            subst hvv1
            exact hsecond 12 (sj_act_jump_pc hf hcpu (hinv_all m1) hstep1 (Or.inl h1))
              (Or.inr (Or.inr rfl))
          | inr h1 =>
            subst hr1
            subst hvv1
            exact hsecond 12 (sj_act_jump_pc hf hcpu (hinv_all m1) hstep1 (Or.inr h1))
              (Or.inr (Or.inr rfl))
      | inr hB =>
        cases hB with
        | inl hB1 =>
          have hr1 := hB1.2.1
          subst hr1
          exact ⟨m1, by omega, Or.inl (Or.inl ⟨.send 0 ⟨1, 0, 1⟩ 0 false none, vv1, d1, cell1,
            w1, rd1, hlab1, rfl, True.intro⟩)⟩
        | inr hC =>
          cases hC with
          | inl hC1 =>
            have hr1 := hC1.2.1
            subst hr1
            exact ⟨m1, by omega, Or.inl (Or.inl ⟨.spawn 0 1 0, vv1, d1, cell1, w1, rd1, hlab1,
              rfl, True.intro⟩)⟩
          | inr hD =>
            have hr1 := hD.2.1
            have hvv1 := hD.2.2
            subst hr1
            subst hvv1
            exact hsecond 9 (sj_act_join_pc hf hcpu (hinv_all m1) hstep1) (Or.inr (Or.inl rfl))
    | inr hR =>
      cases hR.1
  · -- context 1
    by_cases hcrash : ∃ t, n ≤ t ∧ t < a ∧ label t = some (.env .crash)
    · obtain ⟨t, ht1, ht2, ht3⟩ := hcrash
      exact ⟨a, hna, Or.inr (Or.inr ⟨t, ht1, Nat.le_of_lt ht2, ht3⟩)⟩
    · push_neg at hcrash
      have hstarted1_a : (state a).ref.started 1 = true :=
        sj_started1_mono hcpu hinf hstarted a hna (fun t ht1 ht2 => hcrash t ht1 ht2)
      have hstarted1_all : ∀ m, a ≤ m → (state m).ref.started 1 = true :=
        fun m hm => sj_started1_mono hcpu hinf hstarted1_a m hm
          (fun t ht1 _ => hnocras t ht1)
      by_cases hended : ∃ m, a ≤ m ∧ (state m).ref.ended 1 = true
      · obtain ⟨m, hm1, hm2⟩ := hended
        exact ⟨m, Nat.le_trans hna hm1, Or.inr (Or.inl hm2)⟩
      · push_neg at hended
        have henabled1 : ∀ n0, ∃ m, n0 ≤ m ∧
            Enabled (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m) 1 := by
          intro n0
          refine ⟨max n0 a, Nat.le_max_left n0 a, ?_⟩
          exact sj_enabled_one hf hcpu (hinv_all _) (hstarted1_all _ (Nat.le_max_right n0 a))
            (by cases h1 : (state (max n0 a)).ref.ended 1 with
                | false => rfl
                | true => exact absurd h1 (hended _ (Nat.le_max_right n0 a)))
        obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 1 henabled1 a
        have hstep1 : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m1)
            (some (.act 1 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
          rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
          · rwa [hlab1] at hstep
          · rw [hwait] at hlab1
            cases hlab1
        have hform := sj_act_form hf hcpu (hinv_all m1) hstep1 rfl
        cases hform with
        | inl hL => cases hL.1
        | inr hR =>
          obtain ⟨shp, hr1⟩ := hR.2.2.1
          subst hr1
          exact ⟨m1, by omega, Or.inl (Or.inl ⟨.endCtx 1 shp, vv1, d1, cell1, w1, rd1, hlab1, rfl,
            True.intro⟩)⟩


end Gabbro.Core.Goal.M1
