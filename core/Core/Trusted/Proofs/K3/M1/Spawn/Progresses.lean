module

public import Core.Trusted.Proofs.K3.M1.Spawn.Progress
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

/-- Startedness of context `1` is kept along a crash-free stretch of an infinite run: every
    step but a crash leaves the started field unchanged or sets it. -/
theorem sj_started1_mono {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    {u0 : CSys} (hinf : IsInfRun (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h
      u0 state label)
    (hinv_all : ∀ m, SjInv (state m)) {b : Nat}
    (hb : (state b).ref.started 1 = true)
    (hcrashb : ∀ t, b ≤ t → ∀ m, t < m → label t ≠ some (.env .crash)) :
    ∀ m, b ≤ m → (state m).ref.started 1 = true := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hb
  | succ k hk ih =>
    rcases hinf.2 k with hstep | ⟨-, hwait⟩
    · cases hstep with
      | act _ _ _ _ _ _ =>
        cases ‹Option Step› with
        | none => exact ih
        | some r =>
          cases r with
          | spawn c0 c1 d0 =>
            by_cases hb1 : c1 = 1
            · subst hb1
              rfl
            · show upd (state k).ref.started c1 true 1 = true
              rw [updAtOther _ _ hb1]
              exact ih
          | _ => exact ih
      | env _ hout =>
        rename_i r
        cases r with
        | crash => exact (hcrashb k hk _ (Nat.lt_succ_self k) rfl).elim
        | _ => exact ih
      | spec _ _ _ _ _ _ _ => exact ih
      | noise _ _ => exact ih
      | glitch _ hcpu _ _ _ =>
        rw [hc] at hcpu
        cases hcpu
    · rw [hwait]
      exact ih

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
        by_cases hpc5 : ((state m).ctl 0).pc = 5
        · obtain ⟨d, cell, w, v, hstep, -, -⟩ := join_step_sj hf hcpu (hinv_all m) hpc5 hm2
          exact ⟨some (.join 0 1), true, d, cell, w, false, v, hstep⟩
        · exact sj_enabled_zero hf hcpu (hinv_all m) hpc5
      · push_neg at hended
        by_cases hpc5 : ((state (max n0 a)).ctl 0).pc = 5
        · exfalso
          have hpres : ∀ k, ((state (max n0 a + k)).ctl 0).pc = 5 ∧
              (state (max n0 a + k)).ref.ended 1 = false := by
            intro k
            induction k with
            | zero =>
              refine ⟨by simpa using hpc5, ?_⟩
              have hne := hended (max n0 a) (Nat.le_refl _)
              cases h1 : (state (max n0 a)).ref.ended 1 with
              | false => rfl
              | true => exact absurd h1 hne
            | succ k ih =>
              obtain ⟨ihpc, ihend⟩ := ih
              set m := max n0 a + k with hmdef
              have hmge : a ≤ m := by omega
              have hmge' : max n0 a ≤ m := by omega
              have hpc_next : ((state (m + 1)).ctl 0).pc = 5 := by
                by_cases hact0 : ∃ r vv d cell w rd, label m = some (.act 0 r vv d cell w rd)
                · obtain ⟨r, vv, d, cell, w, rd, hlab⟩ := hact0
                  exfalso
                  have hstepm : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h
                      (state m) (some (.act 0 r vv d cell w rd)) (state (m + 1)) := by
                    rcases hinf.2 m with hstep | ⟨hwait, -⟩
                    · rwa [hlab] at hstep
                    · rw [hwait] at hlab
                      cases hlab
                  obtain ⟨-, hform⟩ := sj_act_form hf hcpu (hinv_all m) hstepm rfl
                  rcases hform with ⟨-, (⟨hpc1, -, -⟩ | ⟨hpc1, -, -⟩ | ⟨hpc1, -, -⟩ |
                    ⟨hpc1, hr, -⟩)⟩ | ⟨hc1, -, -, -⟩
                  · rw [ihpc] at hpc1
                    rcases hpc1 with h1 | h1 | h1 <;> omega
                  · rw [ihpc] at hpc1
                    rcases hpc1 with h1 | h1 | h1 | h1 <;> omega
                  · omega
                  · subst hr
                    cases hstepm with
                    | act _ _ _ _ hinstr hexec =>
                      rw [ihpc, pSpawnJoin_instr] at hinstr
                      simp only [show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
                        show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega,
                        ↓reduceIte, Option.some.injEq] at hinstr
                      subst hinstr
                      cases hexec with
                      | join r hj =>
                        have hregA : ((state m).ctl 0).reg 0 = 1 := by
                          have hreg := sj_reg_zero (hinv_all m)
                          rw [if_neg (by rw [ihpc]; omega)] at hreg
                          have haj := ctl_atJoin_fields
                            (hinv_all m).2.2.2.2.2.2.2 0 0 (elaborateText p_spawnjoin)
                          rw [haj.2.1 0]
                          exact hreg
                        rw [hregA] at hj
                        rw [ihend] at hj
                        cases hj
                  · cases hc1
                · have hnoact : ∀ r vv d cell w rd, label m ≠ some (.act 0 r vv d cell w rd) :=
                    fun r vv d cell w rd heq => hact0 ⟨r, vv, d, cell, w, rd, heq⟩
                  rcases hinf.2 m with hstep | ⟨hwait, -⟩
                  · have hpres := sj_pc_preserved_zero hf hcpu (hinv_all m) hstep hnoact
                      (hnocras m hmge)
                    rw [hpres]
                    exact ihpc
                  · rw [hwait]
                    exact ihpc
              have hend_next : (state (m + 1)).ref.ended 1 = false := by
                cases h1 : (state (m + 1)).ref.ended 1 with
                | false => rfl
                | true => exact absurd h1 (hended (m + 1) (by omega))
              exact ⟨hpc_next, hend_next⟩
          have henabled1 : ∀ n0, ∃ m, n0 ≤ m ∧
              Enabled (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m) 1 := by
            intro n0
            refine ⟨max n0 a, Nat.le_max_left n0 a, ?_⟩
            have hpres0 := hpres (max n0 a - max n0 a)
            simp only [Nat.sub_self, Nat.add_zero] at hpres0
            exact sj_enabled_one hf hcpu (hinv_all _) ((hinv_all _).2.2.2.2.1
              (Or.inr (Or.inl hpres0.1))) hpres0.2
          obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 1 henabled1 (max n0 a)
          have hstep1 : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m1)
              (some (.act 1 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
            rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
            · rwa [hlab1] at hstep
            · rw [hwait] at hlab1
              cases hlab1
          obtain ⟨-, hform⟩ := sj_act_form hf hcpu (hinv_all m1) hstep1 rfl
          rcases hform with ⟨hc0, -⟩ | ⟨-, -, hr1, -⟩
          · cases hc0
          · subst hr1
            have hendnext : (state (m1 + 1)).ref.ended 1 = true := by
              cases hstep1 with
              | act _ _ _ _ hinstr hexec =>
                cases hexec
                rfl
            exact hended (m1 + 1) (by omega) hendnext
        · exact ⟨max n0 a, Nat.le_max_left n0 a,
            sj_enabled_zero hf hcpu (hinv_all _) hpc5⟩
    obtain ⟨m1, hm1, r1, vv1, d1, cell1, w1, rd1, hlab1⟩ := hfair 0 henabled0 a
    have hstep1 : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h (state m1)
        (some (.act 0 r1 vv1 d1 cell1 w1 rd1)) (state (m1 + 1)) := by
      rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
      · rwa [hlab1] at hstep
      · rw [hwait] at hlab1
        cases hlab1
    have hsecond : ∀ p : Nat, ((state (m1 + 1)).ctl 0).pc = p → p = 2 ∨ p = 6 ∨ p = 9 →
        ∃ m, n ≤ m ∧ (AdvancesAt (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin).outside
          (deviceCtx p_spawnjoin) state label m 0 ∨
          (state m).ref.ended 0 = true ∨
          ∃ t, n ≤ t ∧ t ≤ m ∧ label t = some (.env .crash)) := by
      intro p hpcnext hp
      have hex2 : ∃ m, m1 + 1 ≤ m ∧ ActsAt label m 0 := hfair 0 henabled0 (m1 + 1)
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
      obtain ⟨-, hform2⟩ := sj_act_form hf hcpu (hinv_all m2) hstep2 rfl
      rcases hform2 with ⟨-, (⟨hpc1, -, -⟩ | ⟨hpc1, hr2, hvv2⟩ | ⟨hpc1, -, -⟩ | ⟨hpc1, -, -⟩)⟩ |
        ⟨hc1, -, -, -⟩
      · exfalso
        rw [hpc2] at hpc1
        rcases hpc1 with h1 | h1 | h1 <;> rcases hp with hp | hp | hp <;> omega
      · subst hr2
        exact ⟨m2, by omega, Or.inl (Or.inl ⟨.send 0 ⟨1, 0, 1⟩ 0 false none, vv2, d2, cell2, w2,
          rd2, hlab2, rfl, True.intro⟩)⟩
      · exfalso
        rw [hpc2] at hpc1
        rcases hp with hp | hp | hp <;> omega
      · exfalso
        rw [hpc2] at hpc1
        rcases hp with hp | hp | hp <;> omega
      · cases hc1
    obtain ⟨-, hform1⟩ := sj_act_form hf hcpu (hinv_all m1) hstep1 rfl
    rcases hform1 with ⟨-, (⟨hpc1, hr1, hvv1⟩ | ⟨hpc1, hr1, hvv1⟩ | ⟨hpc1, hr1, hvv1⟩ |
      ⟨hpc1, hr1, hvv1⟩)⟩ | ⟨hc1, -, -, -⟩
    · rcases hpc1 with h1 | h1 | h1
      · subst hr1
        subst hvv1
        exact hsecond 2 (sj_act_const_pc hf hcpu (hinv_all m1) hstep1 h1) (Or.inl rfl)
      · subst hr1
        subst hvv1
        exact hsecond 9 (sj_act_jump_pc hf hcpu (hinv_all m1) hstep1 (Or.inl h1))
          (Or.inr (Or.inr rfl))
      · subst hr1
        subst hvv1
        exact hsecond 9 (sj_act_jump_pc hf hcpu (hinv_all m1) hstep1 (Or.inr h1))
          (Or.inr (Or.inr rfl))
    · subst hr1
      exact ⟨m1, by omega, Or.inl (Or.inl ⟨.send 0 ⟨1, 0, 1⟩ 0 false none, vv1, d1, cell1, w1,
        rd1, hlab1, rfl, True.intro⟩)⟩
    · subst hr1
      exact ⟨m1, by omega, Or.inl (Or.inl ⟨.spawn 0 1 0, vv1, d1, cell1, w1, rd1, hlab1, rfl,
        True.intro⟩)⟩
    · subst hr1
      exact hsecond 6 (sj_act_join_pc hf hcpu (hinv_all m1) hstep1) (Or.inr (Or.inl rfl))
    · cases hc1
  · -- context 1
    by_cases hcrash : ∃ t, n ≤ t ∧ t < a ∧ label t = some (.env .crash)
    · obtain ⟨t, ht1, ht2, ht3⟩ := hcrash
      exact ⟨a, hna, Or.inr (Or.inr ⟨t, ht1, Nat.le_of_lt ht2, ht3⟩)⟩
    · push_neg at hcrash
      have hstarted1_a : (state a).ref.started 1 = true :=
        sj_started1_mono hf hcpu hinf hinv_all hstarted
          (fun t ht1 m ht2 => hcrash t ht1 (by omega)) a hna
      have hstarted1_all : ∀ m, a ≤ m → (state m).ref.started 1 = true :=
        fun m hm => sj_started1_mono hf hcpu hinf hinv_all hstarted1_a
          (fun t ht1 _ _ => hnocras t (Nat.le_trans hNa ht1)) m hm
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
        obtain ⟨-, hform⟩ := sj_act_form hf hcpu (hinv_all m1) hstep1 rfl
        rcases hform with ⟨hc0, -⟩ | ⟨-, -, hr1, -⟩
        · cases hc0
        · subst hr1
          exact ⟨m1, by omega, Or.inl (Or.inl ⟨.endCtx 1, vv1, d1, cell1, w1, rd1, hlab1, rfl,
            True.intro⟩)⟩


end Gabbro.Core.Goal.M1
