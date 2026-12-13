module

public import Core.Trusted.Proofs.K3.PortableS
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Progress on S for the image of `p0` (assignment A8): on a fair infinite run, thread `0` is
  enabled at every state (the next template step always exists), so fairness steps it again and
  again; its address cycles through the eight template instructions and the output call at
  address `6` advances it. After the last fault, glitch and crash of the run this happens within
  one template cycle, and a thread of the image never waits for the outside.
-/

/-- The number of steps of thread `0` in `[a, m)`. -/
def cntSteps (lb : Nat → S.SEv) (a : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cntSteps lb a m + (if a ≤ m ∧ (lb m).thread = some 0 then 1 else 0)

/-- One more index adds its step count. -/
theorem cntSteps_succ {lb : Nat → S.SEv} {a m : Nat} :
    cntSteps lb a (m + 1) =
      cntSteps lb a m + (if a ≤ m ∧ (lb m).thread = some 0 then 1 else 0) :=
  rfl

/-- No counted step in the interval means a zero count. -/
theorem cntSteps_eq_zero {lb : Nat → S.SEv} {a m : Nat}
    (h : ∀ j, a ≤ j → j < m → (lb j).thread ≠ some 0) : cntSteps lb a m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [cntSteps_succ, if_neg (fun hcond => h m hcond.1 (Nat.lt_succ_self m) hcond.2),
        ih (fun j hj1 hj2 => h j hj1 (by omega)), Nat.add_zero]

/-- Counts add over adjacent intervals. -/
theorem cntSteps_add {lb : Nat → S.SEv} {a b m : Nat} (hab : a ≤ b) (hbm : b ≤ m) :
    cntSteps lb a m = cntSteps lb a b + cntSteps lb b m := by
  induction m, hbm using Nat.le_induction with
  | base =>
      rw [cntSteps_eq_zero (a := b) (m := b) (fun j hj1 hj2 _ => by omega), Nat.add_zero]
  | succ m hm ih =>
      rw [cntSteps_succ, cntSteps_succ (a := b), ih]
      by_cases hc : (lb m).thread = some 0
      · simp only [hc, show a ≤ m by omega, show b ≤ m from hm, and_true, ↓reduceIte]
        omega
      · simp only [hc, and_false, false_and, ↓reduceIte, Nat.add_zero]

/-- Thread `0` can step at every invariant state of the image. -/
theorem enabled0_of_inv {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} (hinv : p0Inv s)
    (hex : (s.threads 0).isSome = true) : S.Enabled (M0.simage p0) os hw s 0 := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hex
  obtain ⟨-, -, -, -, hrip7, -, -, -, -, -, -⟩ := hinv.2.1 t ht
  by_cases h6 : t.rip = 6
  · obtain ⟨s', r, hstep, -⟩ := step_call_one hos hhw hinv ht h6
    exact ⟨_, s', hstep, rfl⟩
  · by_cases h7 : t.rip = 7
    · obtain ⟨s', hstep, -, -⟩ := step_exec_jmp hos hhw hinv ht h7
      exact ⟨_, s', hstep, rfl⟩
    · obtain ⟨i, hcodei⟩ := p0_simage_code_some (show t.rip ≤ 7 by omega)
      obtain (⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩ | ⟨h4, rfl⟩ | ⟨h5, rfl⟩ | ⟨h6v, rfl⟩ |
        ⟨h7v, rfl⟩ | ⟨h8, rfl⟩) := p0_simage_code_cases t.rip i hcodei
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · obtain ⟨s', hstep, -, -⟩ := step_exec_mov hos hhw hinv ht hcodei
        exact ⟨_, s', hstep, rfl⟩
      · exact absurd h7v h6
      · exact absurd h8 h7

/-- Progress on S for the image of `p0`: a fair infinite run advances thread `0` by its output
    call within one template cycle after the last fault, glitch and crash. -/
theorem k3_s_progresses {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.Progresses (M0.simage p0) os hw := by
  intro st lb hInf hFair htail n k t ht hdone
  obtain ⟨hst0, hsteps, hkeepPref⟩ := hInf
  obtain ⟨N, hN⟩ := htail
  have hinv_all : ∀ m, p0Inv (st m) := by
    intro m
    induction m with
    | zero =>
        rw [hst0]
        exact p0_inv_start os
    | succ m ih =>
        exact (s_step_class hos hhw ih (hsteps m)).1
  have hk_of_thread : ∀ (m : Nat) {k : Nat} {t : S.Thread}, (st m).threads k = some t → k = 0 := by
    intro m k t hk
    by_cases hk0 : k = 0
    · exact hk0
    · rw [(hinv_all m).1 k hk0] at hk
      cases hk
  have hthread_exists : ∀ m, ∃ t, (st m).threads 0 = some t := by
    intro m
    induction m with
    | zero =>
        rw [hst0]
        exact Option.isSome_iff_exists.1 Option.isSome_some
    | succ m ih =>
        obtain ⟨t, ht⟩ := ih
        have hex : ((st m).threads 0).isSome = true := by
          rw [ht]
          exact Option.isSome_some
        exact Option.isSome_iff_exists.1 (s_step_thread0 hos hhw (hinv_all m) hex (hsteps m))
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [(hinv_all n).1 k hk0] at ht
      cases ht
  subst hk0
  set a := max n N with ha_def
  have han : n ≤ a := Nat.le_max_left n N
  obtain ⟨t_a, ht_a⟩ := hthread_exists a
  have hrip_a : t_a.rip ≤ 7 := (hinv_all a).2.1 t_a ht_a |>.2.2.2.2.1
  have hrip_all : ∀ m, a ≤ m → ∃ t, (st m).threads 0 = some t ∧
      t.rip = (t_a.rip + cntSteps lb a m) % 8 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        refine ⟨t_a, ht_a, ?_⟩
        have hcnt0 : cntSteps lb a a = 0 :=
          cntSteps_eq_zero (fun j hj1 hj2 _ => Nat.lt_irrefl a (Nat.lt_of_le_of_lt hj1 hj2))
        rw [hcnt0, Nat.add_zero]
        exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hrip_a)).symm
    | succ m hm ih =>
        obtain ⟨t, ht, hri⟩ := ih
        obtain ⟨t2, ht2⟩ := hthread_exists (m + 1)
        have hinv_m := hinv_all m
        obtain ⟨-, hclass⟩ := s_step_class hos hhw hinv_m (hsteps m)
        have hNm : N ≤ m := Nat.le_trans (Nat.le_max_right n N) hm
        set em := lb m with hem_def
        set sm := st m with hsm_def
        set sm1 := st (m + 1) with hsm1_def
        have hstepm := hsteps m
        rw [← hem_def, ← hsm_def, ← hsm1_def] at hstepm
        clear_value em sm sm1
        cases hstepm with
        | exec hk hdone0 hblocked hcode henc hexec hbuflim hflcond hsplitcond =>
            rename_i k t0 t' i m'
            rw [hsm_def] at ht hk hinv_m
            have hk0 : k = 0 := hk_of_thread m hk
            subst hk0
            rw [ht] at hk
            cases hk
            obtain (⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ |
              ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩) := p0_simage_code_cases t.rip i hcode
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show t.rip + 1 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show t.rip + 1 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show t.rip + 1 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show t.rip + 1 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show t.rip + 1 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show t.rip + 1 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
            · cases hexec
            · cases hexec
              refine ⟨_, rfl, ?_⟩
              have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
                rw [cntSteps_succ]
                simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
              rw [hcnt]
              show 0 = (t_a.rip + (cntSteps lb a m + 1)) % 8
              rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip]
        | drain hk _ =>
            simp only [sClassP0] at hclass
        | call hk hdone0 hcode hstops hspawncond hbuflim hblockscond hrword hbytes hans =>
            rename_i k r t0 ps
            rw [hsm_def] at ht hk hinv_m
            have hk0 : k = 0 := hk_of_thread m hk
            subst hk0
            rw [ht] at hk
            cases hk
            obtain ⟨-, hrax1, -, -, -, -, -⟩ := hclass
            obtain ⟨t2, ht2⟩ := hthread_exists (m + 1)
            have hrip6 : t.rip = 6 := by
              have htab := p0_simage_code_table t.rip
              rw [hcode] at htab
              by_cases h0 : t.rip = 0
              · rw [h0] at htab
                simp only [↓reduceIte, Option.some.injEq] at htab
                cases htab
              · by_cases h1 : t.rip = 1
                · rw [h1] at htab
                  simp only [h0, ↓reduceIte, Option.some.injEq] at htab
                  cases htab
                · by_cases h2 : t.rip = 2
                  · rw [h2] at htab
                    simp only [h0, h1, ↓reduceIte, Option.some.injEq] at htab
                    cases htab
                  · by_cases h3 : t.rip = 3
                    · rw [h3] at htab
                      simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at htab
                      cases htab
                    · by_cases h4 : t.rip = 4
                      · rw [h4] at htab
                        simp only [h0, h1, h2, h3, ↓reduceIte, Option.some.injEq] at htab
                        cases htab
                      · by_cases h5 : t.rip = 5
                        · rw [h5] at htab
                          simp only [h0, h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at htab
                          cases htab
                        · by_cases h6 : t.rip = 6
                          · exact h6
                          · by_cases h7 : t.rip = 7
                            · rw [h7] at htab
                              simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte,
                                Option.some.injEq] at htab
                              cases htab
                            · have hle : t.rip ≤ 7 := (hinv_m.2.1 t ht).2.2.2.2.1
                              interval_cases t.rip <;> first
                                | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 |
                                  exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 |
                                  exact absurd rfl h6 | exact absurd rfl h7 | rfl
            have hstop : (st m).stopped os 0 t = none := by
              show (match os.stops (t.reg .rax) t.args with
                | some j => if j = 0 then none else ((st m).threads j).map (fun u => (j, u))
                | none => none) = none
              have hstops_none : os.stops 1 t.args = none := by
                cases hst : os.stops 1 t.args with
                | none => rfl
                | some kk => exact absurd hst ((p0_os_call1 hos).2.1 t.args kk)
              rw [hrax1, hstops_none]
            have hspawn_eq : os.spawn (t.reg .rax) t.args = none := by
              rw [hrax1]
              exact (p0_os_call1 hos).1 t.args
            have hmaps_none : os.maps 1 t.args r = none := by
              rw [hos.mapsAgree, p0_scontract.1, ← p0_simage.2.2.1]
              exact p0_io_one.2.2.2.2.2.2.1 t.args r
            have hrng : os.maps (t.reg .rax) t.args r = none := by
              rw [hrax1]
              exact hmaps_none
            have ht2' : ∃ u2, (S.callState os hw sm 0 t r ps).threads 0 = some u2 ∧
                u2.rip = t.rip + 1 ∧ u2.entry = t.entry ∧ u2.buf = t.buf ++ ps ∧
                u2.done = os.exits (t.reg .rax) ∧ u2.blocked = false ∧
                u2.flags = os.callFlags (t.reg .rax) t.args t.reg t.flags ∧
                ∀ q, q ≠ GReg.rcx → q ≠ GReg.r11 →
                  u2.reg q = (if q = GReg.rax then word r else
                    word (os.callRegs (t.reg .rax) t.args t.reg t.flags q)) := by
              simp only [S.callState, hstop, hspawn_eq, hrng, eq_self_iff_true, ↓reduceIte,
                Option.map_none]
              refine ⟨_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
              · simp only [hrng]
              · intro q hq1 hq2
                by_cases hq : q = GReg.rax
                · subst hq
                  simp only [Thread.next, Thread.set, eq_self_iff_true, ↓reduceIte,
                    show ¬ (GReg.rax = GReg.r11) by decide,
                    show ¬ (GReg.rax = GReg.rcx) by decide]
                · simp only [Thread.next, Thread.set, hq, hq1, hq2, ↓reduceIte]
            obtain ⟨u2, ht2eq, hrip2, -, -, -, -, -, -⟩ := ht2'
            refine ⟨u2, ht2eq, ?_⟩
            rw [hrip2]
            have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m + 1 := by
              rw [cntSteps_succ]
              simp only [← hem_def, hm, SEv.thread, eq_self_iff_true, and_true, ↓reduceIte]
            rw [hcnt]
            rw [(Nat.add_assoc t_a.rip (cntSteps lb a m) 1).symm, Nat.add_mod, ← hri, hrip6]
        | flush _ _ _ _ _ =>
            simp only [sClassP0] at hclass
        | evict =>
            refine ⟨t, ht, ?_⟩
            have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m := by
              have hnc : ¬ (a ≤ m ∧ (lb m).thread = some 0) := by
                intro hcond
                rw [← hem_def] at hcond
                cases hcond.2
              rw [cntSteps_succ]
              simp only [hnc, ↓reduceIte, Nat.add_zero]
            rw [hcnt]
            exact hri
        | crash _ =>
            exact ((hN m hNm).2.2 hem_def.symm).elim
        | fault _ _ =>
            exact ((hN m hNm).1 _ _ hem_def.symm).elim
        | glitch _ _ _ _ _ =>
            exact ((hN m hNm).2.1 _ _ _ hem_def.symm).elim
        | spec hk hdone0 hblocked htrans =>
            refine ⟨t, ht, ?_⟩
            have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m := by
              have hnc : ¬ (a ≤ m ∧ (lb m).thread = some 0) := by
                intro hcond
                rw [← hem_def] at hcond
                cases hcond.2
              rw [cntSteps_succ]
              simp only [hnc, ↓reduceIte, Nat.add_zero]
            rw [hcnt]
            exact hri
        | outside hv =>
            rename_i party a v
            have hkeep := hkeepPref (m + 1)
            have hmem : (st m, S.SEv.outside party a v) ∈ S.prefixOf st lb (m + 1) := by
              have hget : (S.prefixOf st lb (m + 1))[m]? = some (st m, S.SEv.outside party a v) := by
                simp only [S.prefixOf, List.getElem?_map, List.getElem?_range,
                  show m < m + 1 from Nat.lt_succ_self m, ↓reduceIte, Option.map_some]
                rw [← hem_def]
              exact List.mem_iff_getElem?.2 ⟨m, hget⟩
            exact ((s_no_outside (os := os) hkeep).1 m (st m) party a v (by
              have hget : (S.prefixOf st lb (m + 1))[m]? = some (st m, S.SEv.outside party a v) := by
                simp only [S.prefixOf, List.getElem?_map, List.getElem?_range,
                  show m < m + 1 from Nat.lt_succ_self m, ↓reduceIte, Option.map_some]
                rw [← hem_def]
              exact hget)).elim
        | outsideRead =>
            refine ⟨t, ht, ?_⟩
            have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m := by
              have hnc : ¬ (a ≤ m ∧ (lb m).thread = some 0) := by
                intro hcond
                rw [← hem_def] at hcond
                cases hcond.2
              rw [cntSteps_succ]
              simp only [hnc, ↓reduceIte, Nat.add_zero]
            rw [hcnt]
            exact hri
        | sampled _ _ _ _ =>
            refine ⟨t, ht, ?_⟩
            have hcnt : cntSteps lb a (m + 1) = cntSteps lb a m := by
              have hnc : ¬ (a ≤ m ∧ (lb m).thread = some 0) := by
                intro hcond
                rw [← hem_def] at hcond
                cases hcond.2
              rw [cntSteps_succ]
              simp only [hnc, ↓reduceIte, Nat.add_zero]
            rw [hcnt]
            exact hri
        | trap _ _ _ _ _ =>
            simp only [sClassP0] at hclass
        | flushDone _ =>
            simp only [sClassP0] at hclass
        | wait _ _ _ _ _ =>
            simp only [sClassP0] at hclass
        | splitTrap _ _ _ _ _ _ _ =>
            simp only [sClassP0] at hclass
        | outsideOffer _ _ _ _ =>
            simp only [sClassP0] at hclass
        | udTrap _ _ _ _ =>
            simp only [sClassP0] at hclass
  have hFair1 := hFair.1 0 (fun n' => by
    obtain ⟨t, ht⟩ := hthread_exists n'
    exact ⟨n', Nat.le_refl n', enabled0_of_inv hos hhw (hinv_all n') (by rw [ht]; exact Option.isSome_some)⟩)
  have hthread_exists_cnt : ∀ v, ∃ m, a ≤ m ∧ (lb m).thread = some 0 ∧ cntSteps lb a m = v := by
    intro v
    induction v with
    | zero =>
        have hex : ∃ m, a ≤ m ∧ (lb m).thread = some 0 := by
          obtain ⟨m, hm1, hm2⟩ := hFair1 a
          rcases hm2 with hthread | hcrash
          · exact ⟨m, hm1, hthread⟩
          · exact ((hN m (Nat.le_trans (Nat.le_max_right n N) hm1)).2.2 hcrash).elim
        set m0' := Nat.find hex with hm0'_def
        have hm0' : a ≤ m0' ∧ (lb m0').thread = some 0 := Nat.find_spec hex
        refine ⟨m0', hm0'.1, hm0'.2, ?_⟩
        apply cntSteps_eq_zero
        intro j hj1 hj2 hthread
        exact Nat.find_min hex hj2 ⟨hj1, hthread⟩
    | succ v ih =>
        obtain ⟨mv, hmv_ge, hmv_thread, hmv_cnt⟩ := ih
        have hex : ∃ m, mv + 1 ≤ m ∧ (lb m).thread = some 0 := by
          obtain ⟨m, hm1, hm2⟩ := hFair1 (mv + 1)
          rcases hm2 with hthread | hcrash
          · exact ⟨m, hm1, hthread⟩
          · exact ((hN m (Nat.le_trans (Nat.le_trans (Nat.le_max_right n N) hmv_ge)
              (Nat.le_trans (Nat.le_succ mv) hm1))).2.2 hcrash).elim
        set m1' := Nat.find hex with hm1'_def
        have hm1' : mv + 1 ≤ m1' ∧ (lb m1').thread = some 0 := Nat.find_spec hex
        refine ⟨m1', Nat.le_trans hmv_ge (Nat.le_trans (Nat.le_succ mv) hm1'.1), hm1'.2, ?_⟩
        have hcnt1 : cntSteps lb a (mv + 1) = v + 1 := by
          rw [cntSteps_succ]
          simp only [hmv_ge, hmv_thread, and_true, ↓reduceIte, hmv_cnt]
        have hcnt2 : cntSteps lb (mv + 1) m1' = 0 := by
          apply cntSteps_eq_zero
          intro j hj1 hj2 hthread
          exact Nat.find_min hex hj2 ⟨hj1, hthread⟩
        have hadd := cntSteps_add (lb := lb) (a := a) (b := mv + 1) (m := m1')
          (Nat.le_trans hmv_ge (Nat.le_succ mv)) hm1'.1
        rw [hcnt2, hcnt1] at hadd
        rw [hadd, Nat.add_zero]
  have hv : (t_a.rip + (6 + 8 - t_a.rip % 8) % 8) % 8 = 6 := by
    have hx : t_a.rip % 8 < 8 := Nat.mod_lt _ (by decide)
    by_cases hx6 : t_a.rip % 8 ≤ 6
    · have hv1 : (6 + 8 - t_a.rip % 8) % 8 = 6 - t_a.rip % 8 := by
        have h1 : 6 + 8 - t_a.rip % 8 = (6 - t_a.rip % 8) + 8 := by
          have h2 : 6 + 8 - t_a.rip % 8 = 6 + (8 - t_a.rip % 8) :=
            Nat.add_sub_assoc (Nat.le_trans hx6 (by decide : (6 : Nat) ≤ 8)) 6
          rw [h2, show 8 - t_a.rip % 8 = 2 + (6 - t_a.rip % 8) from Nat.add_sub_assoc hx6 2,
            ← Nat.add_assoc]
          exact Nat.add_comm 8 (6 - t_a.rip % 8)
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))]
      rw [Nat.add_mod, Nat.mod_mod, hv1, Nat.add_sub_cancel' hx6]
    · have hx7 : t_a.rip % 8 = 7 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hx) (Nat.lt_of_not_le hx6)
      have hv1 : (6 + 8 - t_a.rip % 8) % 8 = 7 := by
        rw [hx7]
      rw [Nat.add_mod, Nat.mod_mod, hv1, hx7]
  obtain ⟨m, hm_ge, hm_thread, hm_cnt⟩ := hthread_exists_cnt ((6 + 8 - t_a.rip % 8) % 8)
  obtain ⟨tm, htm, hripm⟩ := hrip_all m hm_ge
  have hrip6 : tm.rip = 6 := by
    rw [hm_cnt] at hripm
    exact hripm.trans hv
  obtain ⟨hinv_m, hclass⟩ := s_step_class hos hhw (hinv_all m) (hsteps m)
  refine ⟨m, Nat.le_trans han hm_ge, Or.inl ?_⟩
  have hNm : N ≤ m := Nat.le_trans (Nat.le_max_right n N) hm_ge
  set em := lb m with hem_def
  set sm := st m with hsm_def
  set sm1 := st (m + 1) with hsm1_def
  have hstepm := hsteps m
  rw [← hem_def, ← hsm_def, ← hsm1_def] at hstepm
  clear_value em sm sm1
  cases hstepm with
  | exec hk hdone0 hblocked hcode henc hexec hbuflim hflcond hsplitcond =>
      rename_i k t0 t' i m'
      rw [hsm_def] at htm hk
      have hk0 : k = 0 := hk_of_thread m hk
      subst hk0
      rw [htm] at hk
      cases hk
      obtain (⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩ | ⟨h4, rfl⟩ | ⟨h5, rfl⟩ | ⟨h6v, rfl⟩ |
        ⟨h7v, rfl⟩ | ⟨h8, rfl⟩) := p0_simage_code_cases tm.rip i hcode
      · exact absurd hrip6 (by rw [h1]; decide)
      · exact absurd hrip6 (by rw [h2]; decide)
      · exact absurd hrip6 (by rw [h3]; decide)
      · exact absurd hrip6 (by rw [h4]; decide)
      · exact absurd hrip6 (by rw [h5]; decide)
      · exact absurd hrip6 (by rw [h6v]; decide)
      · cases hexec
      · exact absurd hrip6 (by rw [h8]; decide)
  | drain hk _ =>
      simp only [sClassP0] at hclass
  | call hk hdone0 hcode hstops hspawncond hbuflim hblockscond hrword hbytes hans =>
      rename_i k r t0 ps
      rw [hsm_def] at htm hk
      have hk0 : k = 0 := hk_of_thread m hk
      subst hk0
      rw [htm] at hk
      cases hk
      obtain ⟨-, hrax1, rfl, -, -, -, -⟩ := hclass
      refine Or.inl ⟨1, tm.args, r, [], ?_, Or.inl ?_⟩
      · rw [← hem_def, hrax1]
      · have hout : (M0.simage p0).io.output 1 tm.args =
            some (tm.args.getD 0 0, tm.args.getD 1 0, tm.args.getD 2 0) :=
          congrFun p0_io_one.1 tm.args
        rw [hout]
        rfl
  | flush _ _ _ _ _ =>
      simp only [sClassP0] at hclass
  | evict =>
      simp only [SEv.thread] at hm_thread
      cases hm_thread
  | crash _ =>
      exact ((hN m hNm).2.2 hem_def.symm).elim
  | fault _ _ =>
      exact ((hN m hNm).1 _ _ hem_def.symm).elim
  | glitch _ _ _ _ _ =>
      exact ((hN m hNm).2.1 _ _ _ hem_def.symm).elim
  | spec _ _ _ _ =>
      simp only [SEv.thread] at hm_thread
      cases hm_thread
  | outside hv =>
      rename_i party a v
      have hkeep := hkeepPref (m + 1)
      have hget : (S.prefixOf st lb (m + 1))[m]? = some (st m, S.SEv.outside party a v) := by
        simp only [S.prefixOf, List.getElem?_map, List.getElem?_range,
          show m < m + 1 from Nat.lt_succ_self m, ↓reduceIte, Option.map_some]
        rw [← hem_def]
      exact ((s_no_outside (os := os) hkeep).1 m (st m) party a v hget).elim
  | outsideRead =>
      simp only [SEv.thread] at hm_thread
      cases hm_thread
  | sampled _ _ _ _ =>
      simp only [SEv.thread] at hm_thread
      cases hm_thread
  | trap _ _ _ _ _ =>
      simp only [sClassP0] at hclass
  | flushDone _ =>
      simp only [sClassP0] at hclass
  | wait _ _ _ _ _ =>
      simp only [sClassP0] at hclass
  | splitTrap _ _ _ _ _ _ _ =>
      simp only [sClassP0] at hclass
  | outsideOffer _ _ _ _ =>
      simp only [sClassP0] at hclass
  | udTrap _ _ _ _ =>
      simp only [sClassP0] at hclass

end Gabbro.Core.Goal
