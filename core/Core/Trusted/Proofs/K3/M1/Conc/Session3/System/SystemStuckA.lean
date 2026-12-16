module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.System.SystemWalksA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The stuck-group clause of `SystemKept` over machine A for the session pair
  (assignment K3-W5b, task 1): each component of a system run is an infinite
  run, and on a fair component run context `0` sends again and again after the
  last crash (its acts cycle through the body). A pair of contexts waiting on
  each other for ever would receive no linked message after some step, yet the
  waiting-on program sends after that step, its send is not lost (no step is
  broken), so it is delivered — contradicting the wait. A waiting context fed
  from a program whose receiving context has ended for ever cannot occur: no
  context ever ends in the pair.
-/

/-- One system step of the pair, read at one component: a step of that
    program or nothing. -/
theorem sessSysStep_component {M : CodeModel} {hs : Nat → Hw}
    {u : Nat → CSys} {e : Nat → Option CEv} {v : Nat → CSys}
    (hst : SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring u e v)
    {k : Nat} (hk : k < 2) :
    CStepOrWait (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k "")) (hs k)
      (u k) (e k) (v k) := by
  cases hst
  case solo kk e0 v0 _ hC _ _ =>
    by_cases hkk : k = kk
    · refine Or.inl ?_
      simp only [only, upd, hkk, ↓reduceIte]
      exact hC
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [only, upd, hkk, ↓reduceIte]
  case send kk jj e0 v0 v1 c m _ _ hne hC _ _ hC2 =>
    by_cases hkk : k = kk
    · refine Or.inl ?_
      have h1 : kk ≠ jj := fun hh => hne hh.symm
      simp only [hkk, upd, h1, ↓reduceIte]
      exact hC
    · by_cases hkj : k = jj
      · refine Or.inl ?_
        have h1 : jj ≠ kk := hne
        simp only [hkj, upd, h1, ↓reduceIte]
        exact hC2
      · refine Or.inr ⟨?_, ?_⟩ <;> simp only [upd, hkk, hkj, ↓reduceIte]
  case drop kk jj e0 v0 c m _ hC _ _ =>
    by_cases hkk : k = kk
    · refine Or.inl ?_
      simp only [only, upd, hkk, ↓reduceIte]
      exact hC
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [only, upd, hkk, ↓reduceIte]
  case wait =>
    exact Or.inr ⟨rfl, rfl⟩

/-- A session send in a system step whose delivery is not lost arrives at the
    other program as a receive of question `0`. -/
theorem sessStep_send_delivers {M : CodeModel} {hs : Nat → Hw}
    {u : Nat → CSys} {e : Nat → Option CEv} {v : Nat → CSys}
    (hst : SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring u e v)
    {q p vv d cell w : Nat} (hq2 : q < 2) (hp2 : p < 2) (hpq : p ≠ q)
    (he : e q = some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w
      false))
    (hne : e p ≠ none) :
    ∃ mm, e p = some (.env (.recv 0 mm)) ∧ mm.qid = 0 := by
  have hdelq : deliver (sessWiring.out q) (e q) = some (p, 0, ⟨0, 0, vv⟩) := by
    rw [he]
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · have hp1 : p = 1 := by omega
      rw [hp1]
      exact deliver_sess_send0
    · have hp0 : p = 0 := by omega
      rw [hp0]
      exact deliver_sess_send1
  cases hst
  case solo kk e0 v0 _ _ _ hdel =>
    by_cases hkk : q = kk
    · simp only [only, hkk, ↓reduceIte] at he hdelq
      rw [hdel] at hdelq
      cases hdelq
    · simp only [only, hkk, ↓reduceIte] at he
      cases he
  case send kk jj e0 v0 v1 c mmsg _ _ _ _ hdel _ _ =>
    by_cases hkk : q = kk
    · simp only [hkk, ↓reduceIte] at he hdelq
      rw [hdel] at hdelq
      simp only [Option.some.injEq, Prod.mk.injEq] at hdelq
      obtain ⟨hjp, hc0, hmmsg⟩ := hdelq
      subst hc0
      subst hmmsg
      have hne1 : ¬ (p = kk) := fun hh => hpq (hh.trans hkk.symm)
      refine ⟨{ qid := 0, label := ((fun k => M.decl (sessPair.getD k "")) p).qlabel 0, payload := vv }, ?_, rfl⟩
      simp only [hne1, hjp, ↓reduceIte]
    · simp only [hkk, ↓reduceIte] at he
      by_cases hqj : q = jj
      · simp only [hqj, ↓reduceIte] at he
        cases he
      · simp only [hqj, ↓reduceIte] at he
        cases he
  case drop kk jj e0 v0 c mmsg _ _ hdel _ =>
    by_cases hkk : q = kk
    · simp only [only, hkk, ↓reduceIte] at he hdelq
      rw [hdel] at hdelq
      simp only [Option.some.injEq, Prod.mk.injEq] at hdelq
      have hjp : jj = p := hdelq.1
      have hne1 : ¬ (p = kk) := fun hh => hpq (hh.trans hkk.symm)
      exact (hne (by simp only [only, hne1, ↓reduceIte])).elim
    · simp only [only, hkk, ↓reduceIte] at he
      cases he
  case wait =>
    simp only [] at he
    cases he

/-- Each component of a system run of the pair is an infinite run of its
    program. -/
theorem sessSysRun_infRun {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → Nat → CSys} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = fun k => M.init (sessPair.getD k ""))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) {k : Nat} (hk : k < 2) :
    IsInfRun (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k "")) (hs k)
      (M.init (sessPair.getD k "")) (fun t => state t k) (fun t => label t k) := by
  refine ⟨?_, fun t => sessSysStep_component (hstep t) hk⟩
  show state 0 k = M.init (sessPair.getD k "")
  rw [h0]

/-- The next act (with step and address) of a fair infinite session run after
    the last crash. -/
theorem sess_next_act {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, SessInv (state m))
    {N : Nat} (hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash)) (a : Nat)
    (haN : N ≤ a) :
    ∃ m r vv d cell w rd, a ≤ m ∧ label m = some (.act 0 r vv d cell w rd) ∧
      ((state m).ctl 0).pc = ((state a).ctl 0).pc ∧
      CStep (M.code txt) (M.decl txt) h (state m) (label m) (state (m + 1)) := by
  have henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code txt) (M.decl txt) h (state m) 0 :=
    fun n0 => ⟨n0, Nat.le_refl n0, enabled_sess F hf hc (hinv_all n0)⟩
  obtain ⟨m, ham, hact, hpc⟩ :=
    next_act_pc_sess F hf hc hinf hfair hinv_all henabled hcrash a haN
  obtain ⟨r, vv, d, cell, w, rd, hlab⟩ := hact
  have hstep : CStep (M.code txt) (M.decl txt) h (state m)
      (some (.act 0 r vv d cell w rd)) (state (m + 1)) := by
    rcases hinf.2 m with hstep | ⟨hwait, -⟩
    · rwa [hlab] at hstep
    · rw [hwait] at hlab
      cases hlab
  exact ⟨m, r, vv, d, cell, w, rd, ham, hlab, hpc, by rw [hlab]; exact hstep⟩

/-- An act at the send address of the session body is the (visible) send. -/
theorem sess_act_send_form {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act 0 r vv d cell w rd)) (hpc : (u.ctl 0).pc = 4) :
    ∃ vvv, r = some (.send 0 ⟨0, 0, vvv⟩ 0 false none) ∧ vv = true ∧ rd = false := by
  obtain ⟨-, hev, -⟩ := cstep_sess_class F hf hc hu hs
  rw [he] at hev
  rcases hev with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase |
    hcase | hcase
  · obtain ⟨_, _, _, h1, hpcbad⟩ := hcase
    exact absurd (hpc.symm.trans hpcbad) (by omega)
  · obtain ⟨_, _, _, h1, hpcbad⟩ := hcase
    exact absurd (hpc.symm.trans hpcbad) (by omega)
  · obtain ⟨_, _, _, h1, hpcbad⟩ := hcase
    exact absurd (hpc.symm.trans hpcbad) (by omega)
  · obtain ⟨vvv, _, _, _, h1, -, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨-, hr, hvv, -, -, -, hrd⟩ := h1
    exact ⟨vvv, hr, hvv, hrd⟩
  · obtain ⟨_, _, _, h1, hpcbad⟩ := hcase
    exact absurd (hpc.symm.trans hpcbad) (by omega)
  · obtain ⟨_, h1, -, -⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · simp only [Option.some.injEq, reduceCtorEq] at hcase
  · obtain ⟨_, h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨_, _, h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1

/-- After the last crash, context `0` of a fair infinite session run sends. -/
theorem sess_send_after {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, SessInv (state m))
    {N : Nat} (hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash)) (a : Nat)
    (haN : N ≤ a) :
    ∃ m vv d cell w, a ≤ m ∧
      label m = some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w
        false) := by
  obtain (hpcA | hpcA | hpcA | hpcA | hpcA) := (hinv_all a).2.1
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = 1 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcnext2 := act_pc_next_sess F hf hc (hinv_all m2) hstep2 hlab2
    have hpcB : ((state m2).ctl 0).pc = 2 := by
      rw [hpc2, hpcnext1.1 hpcA1]
    obtain ⟨m3, r3, vv3, d3, cell3, w3, rd3, ham3, hlab3, hpc3, hstep3⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m2 + 1) (by omega)
    have hpcnext3 := act_pc_next_sess F hf hc (hinv_all m3) hstep3 hlab3
    have hpcC : ((state m3).ctl 0).pc = 3 := by
      rw [hpc3, hpcnext2.2.1 hpcB]
    obtain ⟨m4, r4, vv4, d4, cell4, w4, rd4, ham4, hlab4, hpc4, hstep4⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m3 + 1) (by omega)
    have hpcD : ((state m4).ctl 0).pc = 4 := by
      rw [hpc4, hpcnext3.2.2.1 hpcC]
    obtain ⟨vv5, hr4, hvv4, hrd4⟩ :=
      sess_act_send_form F hf hc (hinv_all m4) hstep4 hlab4 hpcD
    exact ⟨m4, vv5, d4, cell4, w4, by omega, by rw [hlab4, hr4, hvv4, hrd4]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = 2 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcnext2 := act_pc_next_sess F hf hc (hinv_all m2) hstep2 hlab2
    have hpcB : ((state m2).ctl 0).pc = 3 := by
      rw [hpc2, hpcnext1.2.1 hpcA1]
    obtain ⟨m3, r3, vv3, d3, cell3, w3, rd3, ham3, hlab3, hpc3, hstep3⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m2 + 1) (by omega)
    have hpcC : ((state m3).ctl 0).pc = 4 := by
      rw [hpc3, hpcnext2.2.2.1 hpcB]
    obtain ⟨vv4, hr3, hvv3, hrd3⟩ :=
      sess_act_send_form F hf hc (hinv_all m3) hstep3 hlab3 hpcC
    exact ⟨m3, vv4, d3, cell3, w3, by omega, by rw [hlab3, hr3, hvv3, hrd3]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = 3 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcB : ((state m2).ctl 0).pc = 4 := by
      rw [hpc2, hpcnext1.2.2.1 hpcA1]
    obtain ⟨vv3, hr2, hvv2, hrd2⟩ :=
      sess_act_send_form F hf hc (hinv_all m2) hstep2 hlab2 hpcB
    exact ⟨m2, vv3, d2, cell2, w2, by omega, by rw [hlab2, hr2, hvv2, hrd2]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcA1 : ((state m1).ctl 0).pc = 4 := by rw [hpc1]; exact hpcA
    obtain ⟨vv2, hr1, hvv1, hrd1⟩ :=
      sess_act_send_form F hf hc (hinv_all m1) hstep1 hlab1 hpcA1
    exact ⟨m1, vv2, d1, cell1, w1, ham1, by rw [hlab1, hr1, hvv1, hrd1]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = 5 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcnext2 := act_pc_next_sess F hf hc (hinv_all m2) hstep2 hlab2
    have hpcB : ((state m2).ctl 0).pc = 2 := by
      rw [hpc2, hpcnext1.2.2.2.2 hpcA1]
    obtain ⟨m3, r3, vv3, d3, cell3, w3, rd3, ham3, hlab3, hpc3, hstep3⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m2 + 1) (by omega)
    have hpcnext3 := act_pc_next_sess F hf hc (hinv_all m3) hstep3 hlab3
    have hpcC : ((state m3).ctl 0).pc = 3 := by
      rw [hpc3, hpcnext2.2.1 hpcB]
    obtain ⟨m4, r4, vv4, d4, cell4, w4, rd4, ham4, hlab4, hpc4, hstep4⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m3 + 1) (by omega)
    have hpcD : ((state m4).ctl 0).pc = 4 := by
      rw [hpc4, hpcnext3.2.2.1 hpcC]
    obtain ⟨vv5, hr4, hvv4, hrd4⟩ :=
      sess_act_send_form F hf hc (hinv_all m4) hstep4 hlab4 hpcD
    exact ⟨m4, vv5, d4, cell4, w4, by omega, by rw [hlab4, hr4, hvv4, hrd4]⟩

/-- The stuck-group clause of `SystemKept` for the session pair over A. -/
theorem k3m1_sess_sysStuck {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → Nat → CSys} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = fun k => M.init (sessPair.getD k ""))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    sessWiring.Ranked → (∀ k, k < 2 →
      FairRun (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k ""))
        (hs k) (fun t => state t k) (fun t => label t k)) →
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
      (∀ s, t₀ ≤ s → ¬ Broken sessWiring 2 label s) ∧ ∀ p ∈ g,
        (∃ p' ∈ g, StuckOn sessWiring ((fun k => M.code (sessPair.getD k "")) p.1) p.1
          p'.1 state label t₀ p.2) ∨
        (∃ p', StuckOn sessWiring ((fun k => M.code (sessPair.getD k "")) p.1) p.1 p'
          state label t₀ p.2 ∧
          ∃ x ∈ sessWiring.out p.1, x.prog = p' ∧ ∀ t, t₀ ≤ t →
            (state t p').ref.ended x.dst = true) := by
  intro _ hfair hex
  obtain ⟨t0, g, hgne, hnotBroken, hg⟩ := hex
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hgne
  obtain ⟨hinv, -⟩ := sessSysRun_inv hE hrows h0 hstep
  rcases hg p hp with ⟨p', -, hstuck⟩ | ⟨p', hstuck, x, hx, hprog, hended⟩
  · -- The waiting member waits on the other, which nevertheless sends.
    obtain ⟨hnoRecv, hwaits⟩ := hstuck
    obtain ⟨t', -, hwait⟩ := hwaits t0 (Nat.le_refl t0)
    have hchar := sess_waitsOn_char hE (hinv t' p.1 (by
      obtain ⟨mm, qq, -, -, -, -, hfeeds⟩ := hwait
      obtain ⟨xx, hxx, hprogx, -, -⟩ := hfeeds
      rcases sessWiring_out p'.1 xx hxx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have : p.1 = 1 := hprogx.symm
        omega
      · have : p.1 = 0 := hprogx.symm
        omega)) hwait
    obtain ⟨hp1lt, hp2, -, hpne, -, hp1'lt⟩ := hchar
    -- The fed-from program `p'.1` sends after `t0` (fair, crash-free there).
    have hcrash : ∀ k, t0 ≤ k → label k p'.1 ≠ some (.env .crash) := by
      intro k hk hlab
      exact hnotBroken k hk ⟨p'.1, hp1'lt, Or.inl hlab⟩
    have hF : SessFacts M (sessPair.getD p'.1 "") := by
      rcases (by omega : p'.1 = 0 ∨ p'.1 = 1) with hh | hh
      · rw [hh]
        exact (sessPair_facts hE).1
      · rw [hh]
        exact (sessPair_facts hE).2
    obtain ⟨hfq, hcq⟩ := sessPair_faultfree hE hrows hp1'lt
    have hsend := sess_send_after hF hfq hcq
      (sessSysRun_infRun hE hrows h0 hstep hp1'lt)
      (hfair p'.1 hp1'lt)
      (fun m => hinv m p'.1 hp1'lt) hcrash t0 (Nat.le_refl t0)
    obtain ⟨m, vv, d, cell, w, hm, hlabm⟩ := hsend
    -- Its send is delivered to `p.1` (no step is broken there).
    have hdel : deliver (sessWiring.out p'.1) (label m p'.1) =
        some (p.1, 0, ⟨0, 0, vv⟩) := by
      rw [hlabm]
      rcases (by omega : p'.1 = 0 ∨ p'.1 = 1) with hh | hh
      · rw [hh] at hpne ⊢
        have hp10 : p.1 = 1 := by omega
        rw [hp10]
        exact deliver_sess_send0
      · rw [hh] at hpne ⊢
        have hp10 : p.1 = 0 := by omega
        rw [hp10]
        exact deliver_sess_send1
    have hrecvlabel : label m p.1 ≠ none := by
      intro hnone
      exact hnotBroken m hm ⟨p'.1, hp1'lt, Or.inr ⟨p.1, 0, ⟨0, 0, vv⟩, hdel, hnone⟩⟩
    -- Hence the system step at `m` delivers the send to `p.1`.
    obtain ⟨mm, hrec, hqid0⟩ := sessStep_send_delivers (hstep m) hp1'lt hp1lt
      (fun hh => hpne hh.symm) hlabm hrecvlabel
    have hmem : (⟨0, p.1, 0, 0⟩ : Wire) ∈ sessWiring.out p'.1 := by
      rcases (by omega : p'.1 = 0 ∨ p'.1 = 1) with hh | hh
      · have hp10 : p.1 = 1 := by omega
        rw [hh, hp10]
        have ho : sessWiring.out 0 = [⟨0, 1, 0, 0⟩] := rfl
        rw [ho]
        exact List.mem_singleton_self _
      · have hp10 : p.1 = 0 := by omega
        rw [hh, hp10]
        have ho : sessWiring.out 1 = [⟨0, 0, 0, 0⟩] := rfl
        rw [ho]
        exact List.mem_singleton_self _
    exact hnoRecv m mm hm (by rw [hp2]; exact hrec)
      ⟨⟨0, p.1, 0, 0⟩, hmem, rfl, hp2.symm, hqid0.symm⟩
  · -- No context of the pair ever ends, so the ended disjunct cannot occur.
    have hp'2 : p' < 2 := by
      rcases sessWiring_out p.1 x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have : p' = 1 := hprog.symm
        omega
      · have : p' = 0 := hprog.symm
        omega
    have hend := hended t0 (Nat.le_refl t0)
    rw [(hinv t0 p' hp'2).1.2.1 x.dst] at hend
    cases hend

end Gabbro.Core.Goal.M1.Session
