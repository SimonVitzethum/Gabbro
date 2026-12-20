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
    {u : (Nat → CSys) × Buffer} {e : Nat → Option CEv} {v : (Nat → CSys) × Buffer}
    (hst : SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring u e v)
    {k : Nat} (hk : k < 2) :
    CStepOrWait (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k "")) (hs k)
      (u.1 k) (e k) (v.1 k) := by
  cases hst
  case solo kk e0 v0 _ hC _ _ =>
    by_cases hkk : k = kk
    · refine Or.inl ?_
      simp only [only, upd, hkk, ↓reduceIte]
      exact hC
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [only, upd, hkk, ↓reduceIte]
  case sendIns kk jj e0 v0 c m _ _ hC _ =>
    by_cases hkk : k = kk
    · refine Or.inl ?_
      simp only [only, upd, hkk, ↓reduceIte]
      exact hC
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [only, upd, hkk, ↓reduceIte]
  case deliverBuf kk jj c m v0 _ _ _ _ _ hC =>
    by_cases hkk : k = jj
    · refine Or.inl ?_
      simp only [only, upd, hkk, ↓reduceIte]
      exact hC
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [only, upd, hkk, ↓reduceIte]
  case dup _ _ _ =>
    exact Or.inr ⟨rfl, rfl⟩
  case dropBuf _ _ _ _ =>
    exact Or.inr ⟨rfl, rfl⟩
  case corrupt _ _ _ _ _ _ _ _ _ _ =>
    exact Or.inr ⟨rfl, rfl⟩
  case wait =>
    exact Or.inr ⟨rfl, rfl⟩

/-- A session send in a system step is put into the buffer, addressed to the peer program
    at context `0` with its payload unchanged. -/
theorem sessStep_send_buffered {M : CodeModel} {hs : Nat → Hw}
    {u : (Nat → CSys) × Buffer} {e : Nat → Option CEv} {v : (Nat → CSys) × Buffer}
    (hst : SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring u e v)
    {q p vv d cell w : Nat} (hq2 : q < 2) (hp2 : p < 2) (hpq : p ≠ q)
    (he : e q = some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w
      false)) :
    (q, p, 0, ⟨0, 0, vv⟩) ∈ v.2 := by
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
  case solo kk e0 v0 _ _ hdel _ =>
    by_cases hkk : q = kk
    · simp only [only, hkk, ↓reduceIte] at he hdelq
      rw [hdel] at hdelq
      cases hdelq
    · simp only [only, hkk, ↓reduceIte] at he
      cases he
  case sendIns kk jj e0 v0 c m _ _ _ hdel =>
    by_cases hkk : q = kk
    · subst hkk
      simp only [only, ↓reduceIte] at he hdelq
      rw [hdel] at hdelq
      simp only [Option.some.injEq, Prod.mk.injEq] at hdelq
      obtain ⟨hjp, hc0, hmmsg⟩ := hdelq
      subst hc0
      subst hmmsg
      subst hjp
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp only [only, hkk, ↓reduceIte] at he
      cases he
  case deliverBuf buf0 buf1 kk jj c m v0 _ _ _ _ _ _ =>
    by_cases hqj : q = jj
    · simp only [only, hqj, ↓reduceIte, Option.some.injEq] at he
      cases he
    · simp only [only, hqj, ↓reduceIte] at he
      cases he
  case dup _ _ _ =>
    simp only [] at he
    cases he
  case dropBuf _ _ _ _ =>
    simp only [] at he
    cases he
  case corrupt _ _ _ _ _ _ _ _ _ _ =>
    simp only [] at he
    cases he
  case wait =>
    simp only [] at he
    cases he

/-- Each component of a system run of the pair is an infinite run of its
    program. -/
theorem sessSysRun_infRun {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = ((fun k => M.init (sessPair.getD k "")), []))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) {k : Nat} (hk : k < 2) :
    IsInfRun (M.code (sessPair.getD k "")) (M.decl (sessPair.getD k "")) (hs k)
      (M.init (sessPair.getD k "")) (fun t => (state t).1 k) (fun t => label t k) := by
  refine ⟨?_, fun t => sessSysStep_component (hstep t) hk⟩
  show (state 0).1 k = M.init (sessPair.getD k "")
  rw [h0]

/-- The next act (with step and address) of a fair infinite session run after
    the last crash. -/
theorem sess_next_act {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, SessInv base (state m))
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
theorem sess_act_send_form {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessInv base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act 0 r vv d cell w rd)) (hpc : (u.ctl 0).pc = base + 3) :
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
theorem sess_send_after {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, SessInv base (state m))
    {N : Nat} (hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash)) (a : Nat)
    (haN : N ≤ a) :
    ∃ m vv d cell w, a ≤ m ∧
      label m = some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w
        false) := by
  obtain (hpcA | hpcA | hpcA | hpcA | hpcA) := (hinv_all a).2.1
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = base := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcnext2 := act_pc_next_sess F hf hc (hinv_all m2) hstep2 hlab2
    have hpcB : ((state m2).ctl 0).pc = base + 1 := by
      rw [hpc2, hpcnext1.1 hpcA1]
    obtain ⟨m3, r3, vv3, d3, cell3, w3, rd3, ham3, hlab3, hpc3, hstep3⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m2 + 1) (by omega)
    have hpcnext3 := act_pc_next_sess F hf hc (hinv_all m3) hstep3 hlab3
    have hpcC : ((state m3).ctl 0).pc = base + 2 := by
      rw [hpc3, hpcnext2.2.1 hpcB]
    obtain ⟨m4, r4, vv4, d4, cell4, w4, rd4, ham4, hlab4, hpc4, hstep4⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m3 + 1) (by omega)
    have hpcD : ((state m4).ctl 0).pc = base + 3 := by
      rw [hpc4, hpcnext3.2.2.1 hpcC]
    obtain ⟨vv5, hr4, hvv4, hrd4⟩ :=
      sess_act_send_form F hf hc (hinv_all m4) hstep4 hlab4 hpcD
    exact ⟨m4, vv5, d4, cell4, w4, by omega, by rw [hlab4, hr4, hvv4, hrd4]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = base + 1 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcnext2 := act_pc_next_sess F hf hc (hinv_all m2) hstep2 hlab2
    have hpcB : ((state m2).ctl 0).pc = base + 2 := by
      rw [hpc2, hpcnext1.2.1 hpcA1]
    obtain ⟨m3, r3, vv3, d3, cell3, w3, rd3, ham3, hlab3, hpc3, hstep3⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m2 + 1) (by omega)
    have hpcC : ((state m3).ctl 0).pc = base + 3 := by
      rw [hpc3, hpcnext2.2.2.1 hpcB]
    obtain ⟨vv4, hr3, hvv3, hrd3⟩ :=
      sess_act_send_form F hf hc (hinv_all m3) hstep3 hlab3 hpcC
    exact ⟨m3, vv4, d3, cell3, w3, by omega, by rw [hlab3, hr3, hvv3, hrd3]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = base + 2 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcB : ((state m2).ctl 0).pc = base + 3 := by
      rw [hpc2, hpcnext1.2.2.1 hpcA1]
    obtain ⟨vv3, hr2, hvv2, hrd2⟩ :=
      sess_act_send_form F hf hc (hinv_all m2) hstep2 hlab2 hpcB
    exact ⟨m2, vv3, d2, cell2, w2, by omega, by rw [hlab2, hr2, hvv2, hrd2]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcA1 : ((state m1).ctl 0).pc = base + 3 := by rw [hpc1]; exact hpcA
    obtain ⟨vv2, hr1, hvv1, hrd1⟩ :=
      sess_act_send_form F hf hc (hinv_all m1) hstep1 hlab1 hpcA1
    exact ⟨m1, vv2, d1, cell1, w1, ham1, by rw [hlab1, hr1, hvv1, hrd1]⟩
  · obtain ⟨m1, r1, vv1, d1, cell1, w1, rd1, ham1, hlab1, hpc1, hstep1⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash a haN
    have hpcnext1 := act_pc_next_sess F hf hc (hinv_all m1) hstep1 hlab1
    have hpcA1 : ((state m1).ctl 0).pc = base + 4 := by rw [hpc1]; exact hpcA
    obtain ⟨m2, r2, vv2, d2, cell2, w2, rd2, ham2, hlab2, hpc2, hstep2⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m1 + 1) (by omega)
    have hpcnext2 := act_pc_next_sess F hf hc (hinv_all m2) hstep2 hlab2
    have hpcB : ((state m2).ctl 0).pc = base + 1 := by
      rw [hpc2, hpcnext1.2.2.2.2 hpcA1]
    obtain ⟨m3, r3, vv3, d3, cell3, w3, rd3, ham3, hlab3, hpc3, hstep3⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m2 + 1) (by omega)
    have hpcnext3 := act_pc_next_sess F hf hc (hinv_all m3) hstep3 hlab3
    have hpcC : ((state m3).ctl 0).pc = base + 2 := by
      rw [hpc3, hpcnext2.2.1 hpcB]
    obtain ⟨m4, r4, vv4, d4, cell4, w4, rd4, ham4, hlab4, hpc4, hstep4⟩ :=
      sess_next_act F hf hc hinf hfair hinv_all hcrash (m3 + 1) (by omega)
    have hpcD : ((state m4).ctl 0).pc = base + 3 := by
      rw [hpc4, hpcnext3.2.2.1 hpcC]
    obtain ⟨vv5, hr4, hvv4, hrd4⟩ :=
      sess_act_send_form F hf hc (hinv_all m4) hstep4 hlab4 hpcD
    exact ⟨m4, vv5, d4, cell4, w4, by omega, by rw [hlab4, hr4, hvv4, hrd4]⟩

/-- The first step at or after `lo` at which `f` reaches at most `thr`, from any such step. -/
theorem exists_first_ge {f : Nat → Nat} {thr lo : Nat} :
    ∀ s, lo ≤ s → f s ≤ thr →
    ∃ s0, lo ≤ s0 ∧ f s0 ≤ thr ∧ ∀ s', lo ≤ s' → s' < s0 → thr < f s' := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs1 hsle
    by_cases hmin : ∀ s', lo ≤ s' → s' < s → thr < f s'
    · exact ⟨s, hs1, hsle, hmin⟩
    · push_neg at hmin
      obtain ⟨s', hs'1, hs'lt, hs'le⟩ := hmin
      exact ih s' hs'lt hs'1 hs'le

/-- A session send step appends exactly its own entry: the count of that entry grows by one. -/
theorem sess_send_count_succ {M : CodeModel} {hs : Nat → Hw}
    {u : (Nat → CSys) × Buffer} {e : Nat → Option CEv} {v : (Nat → CSys) × Buffer}
    {q p vv d cell w : Nat}
    (hst : SysStep (fun k => M.code (sessPair.getD k "")) (fun k => M.decl (sessPair.getD k ""))
      hs 2 sessWiring u e v)
    (hdelm : deliver (sessWiring.out q) (e q) = some (p, 0, ⟨0, 0, vv⟩))
    (hlabm : e q = some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true d cell w false)) :
    v.2.count (q, p, 0, ⟨0, 0, vv⟩) = u.2.count (q, p, 0, ⟨0, 0, vv⟩) + 1 := by
  cases hst
  case sendIns kk jj e0 v0 c0 m0 _ _ _ hdel =>
    by_cases hkk : q = kk
    · simp only [only, hkk, ↓reduceIte] at hlabm hdelm
      rw [hdel] at hdelm
      simp only [Option.some.injEq, Prod.mk.injEq] at hdelm
      obtain ⟨hjp, hc0, hmmsg⟩ := hdelm
      subst hc0
      subst hmmsg
      subst hjp
      rw [hkk, List.count_append]
      simp only [List.count_cons, List.count_nil, ↓reduceIte, Nat.add_zero,
        beq_self_eq_true]
    · simp only [only, hkk, ↓reduceIte] at hlabm
      cases hlabm
  case solo kk e0 v0 _ _ hdel _ =>
    by_cases hkk : q = kk
    · simp only [only, hkk, ↓reduceIte] at hlabm hdelm
      rw [hdel] at hdelm
      cases hdelm
    · simp only [only, hkk, ↓reduceIte] at hlabm
      cases hlabm
  case deliverBuf _ jj c0 m0 v0 _ _ _ _ _ _ =>
    by_cases hkk : q = jj
    · simp only [only, hkk, ↓reduceIte, Option.some.injEq] at hlabm
      cases hlabm
    · simp only [only, hkk, ↓reduceIte] at hlabm
      cases hlabm
  case dup _ _ _ =>
    simp only [] at hlabm
    cases hlabm
  case dropBuf _ _ _ _ =>
    simp only [] at hlabm
    cases hlabm
  case corrupt _ _ _ _ _ _ _ _ _ _ =>
    simp only [] at hlabm
    cases hlabm
  case wait =>
    simp only [] at hlabm
    cases hlabm

/-- The appended occurrence of an expected send is delivered: its `BufferFair` duty (at the
    occurrence index the append created) ends by delivery, by loss of this occurrence, or by an
    end crash; the first two are excluded by the expected-send conjuncts below the crash cases,
    and the delivery case is the first step at which the net count reaches the threshold. -/
theorem sess_duty_delivery {state : Nat → (Nat → CSys) × Buffer}
    {label : Nat → Nat → Option CEv} {t0 m p p' vv : Nat}
    (hfairBuf : BufferFair state label)
    (hm : t0 ≤ m)
    (hcrashExp : ∀ s, m ≤ s → label s p' ≠ some (.env .crash))
    (hcrashRecv : ∀ s, t0 ≤ s → label s p ≠ some (.env .crash))
    (hnotLostExp : ∀ s, m + 1 ≤ s →
      (state (s + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) ≤
        (state (m + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) - 1 -
          (state m).2.count (p', p, 0, ⟨0, 0, vv⟩) →
      (∀ s', m + 1 ≤ s' → s' < s →
        (state (m + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) - 1 -
          (state m).2.count (p', p, 0, ⟨0, 0, vv⟩) <
          (state (s' + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩)) →
      ∃ mm', label s p = some (.env (.recv 0 mm')) ∧ mm'.qid = (⟨0, 0, vv⟩ : Msg).qid ∧
        mm'.payload = (⟨0, 0, vv⟩ : Msg).payload ∧
        (state (s + 1)).2 = (state s).2.erase (p', p, 0, ⟨0, 0, vv⟩))
    (hcountEq : (state (m + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) =
      (state m).2.count (p', p, 0, ⟨0, 0, vv⟩) + 1) :
    ∃ t', m + 1 ≤ t' ∧ ∃ mm', label t' p = some (.env (.recv 0 mm')) ∧
      mm'.qid = (⟨0, 0, vv⟩ : Msg).qid ∧ mm'.payload = (⟨0, 0, vv⟩ : Msg).payload := by
  have hi_lt : (state m).2.count (p', p, 0, ⟨0, 0, vv⟩) <
      (state (m + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) := by
    rw [hcountEq]; omega
  have hexists : ∃ s, m + 1 ≤ s ∧ (state (s + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) ≤
      (state (m + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) - 1 -
        (state m).2.count (p', p, 0, ⟨0, 0, vv⟩) := by
    rcases hfairBuf (m + 1) p' p 0 ⟨0, 0, vv⟩
        ((state m).2.count (p', p, 0, ⟨0, 0, vv⟩)) hi_lt with
      ⟨s, hs, hlabcr⟩ | ⟨s, hs, -, -, hthr⟩ | ⟨t', ht'm, -, -, hthr⟩
    · rcases hlabcr with hlab | hlab
      · exact (hcrashExp s (Nat.le_trans (Nat.le_succ m) hs) hlab).elim
      · exact (hcrashRecv s (le_trans hm (Nat.le_trans (Nat.le_succ m) hs)) hlab).elim
    · exact ⟨s, hs, hthr⟩
    · exact ⟨t', ht'm, hthr⟩
  obtain ⟨s, hs1, hsle⟩ := hexists
  obtain ⟨s0, hs0ge, hs0le, hfirst⟩ := exists_first_ge
    (f := fun s => (state (s + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩))
    (thr := (state (m + 1)).2.count (p', p, 0, ⟨0, 0, vv⟩) - 1 -
      (state m).2.count (p', p, 0, ⟨0, 0, vv⟩)) (lo := m + 1) s hs1 hsle
  obtain ⟨mm', hrec', hqid', hpay', -⟩ := hnotLostExp s0 hs0ge hs0le hfirst
  exact ⟨s0, hs0ge, mm', hrec', hqid', hpay'⟩

/-- The stuck-group clause of `SystemKept` for the session pair over A. -/
theorem k3m1_sess_sysStuck {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {state : Nat → (Nat → CSys) × Buffer} {label : Nat → Nat → Option CEv}
    (h0 : state 0 = ((fun k => M.init (sessPair.getD k "")), []))
    (hstep : ∀ t, SysStep (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring (state t) (label t)
      (state (t + 1))) :
    sessWiring.Ranked → SystemFair (fun k => M.code (sessPair.getD k ""))
      (fun k => M.decl (sessPair.getD k "")) hs 2 sessWiring state label →
    ¬ ∃ (t₀ : Nat) (g : List (Nat × Ctx)), g ≠ [] ∧
      (∀ s, t₀ ≤ s → ∀ p ∈ g, label s p.1 ≠ some (.env .crash)) ∧
      (∀ t k j c m, (∃ p ∈ g, p.1 = j ∧ p.2 = c) →
        ExpectedSend sessWiring (fun k => M.code (sessPair.getD k "")) state label t₀ t k j c m →
        (∀ s, t ≤ s → label s k ≠ some (.env .crash)) ∧
        (∀ s, t + 1 ≤ s →
          (state (s + 1)).2.count (k, j, c, m) ≤
            (state (t + 1)).2.count (k, j, c, m) - 1 - (state t).2.count (k, j, c, m) →
          (∀ s', t + 1 ≤ s' → s' < s →
            (state (t + 1)).2.count (k, j, c, m) - 1 - (state t).2.count (k, j, c, m) <
              (state (s' + 1)).2.count (k, j, c, m)) →
          ∃ m', label s j = some (.env (.recv c m')) ∧ m'.qid = m.qid ∧
            m'.payload = m.payload ∧ (state (s + 1)).2 = (state s).2.erase (k, j, c, m))) ∧
      ∀ p ∈ g,
        (∃ p' ∈ g, StuckOn sessWiring ((fun k => M.code (sessPair.getD k "")) p.1) p.1
          p'.1 (fun t => (state t).1) label t₀ p.2) ∨
        (∃ p', StuckOn sessWiring ((fun k => M.code (sessPair.getD k "")) p.1) p.1 p'
          (fun t => (state t).1) label t₀ p.2 ∧
          ∃ x ∈ sessWiring.out p.1, x.prog = p' ∧ ∀ t, t₀ ≤ t →
            ((state t).1 p').ref.ended x.dst = true) := by
  intro _ hfairSys hex
  obtain ⟨hfair, hfairBuf⟩ := hfairSys
  obtain ⟨t0, g, hgne, hcrashFree, hexpected, hg⟩ := hex
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hgne
  obtain ⟨hinv, -⟩ := sessSysRun_inv hE hrows h0 hstep
  rcases hg p hp with ⟨p', hp'mem, hstuck⟩ | ⟨p', hstuck, x, hx, hprog, hended⟩
  · -- The waiting member waits on the other, which nevertheless sends.
    obtain ⟨hnoRecv, hwaits⟩ := hstuck
    obtain ⟨t'w, ht'w, hwait⟩ := hwaits t0 (Nat.le_refl t0)
    have hchar := sess_waitsOn_char hE (hinv t'w p.1 (by
      obtain ⟨mm, qq, -, -, -, -, hfeeds⟩ := hwait
      obtain ⟨xx, hxx, hprogx, -, -⟩ := hfeeds
      rcases sessWiring_out p'.1 xx hxx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have : p.1 = 1 := hprogx.symm
        omega
      · have : p.1 = 0 := hprogx.symm
        omega)) hwait
    obtain ⟨hp1lt, hp2, hpc5, hpne, hreg0, hp1'lt⟩ := hchar
    -- The fed-from program `p'.1` sends after `t0` (fair, crash-free there).
    have hcrash : ∀ k, t0 ≤ k → label k p'.1 ≠ some (.env .crash) :=
      fun k hk => hcrashFree k hk p' hp'mem
    have hF : SessFacts M (sessPair.getD p'.1 "") pSessAD.length := by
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
    -- Its send is delivered to `p.1`: the duty for this occurrence ends only by a crash of
    -- an end (excluded from `t0` on), by loss of this entry (excluded by `hnotLost`), or by
    -- delivery, which `StuckOn` excludes.
    have hbufmem : (p'.1, p.1, 0, ⟨0, 0, vv⟩) ∈ (state (m + 1)).2 :=
      sessStep_send_buffered (hstep m) hp1'lt hp1lt (fun hh => hpne hh.symm) hlabm
    have hdelm : deliver (sessWiring.out p'.1) (label m p'.1) =
        some (p.1, 0, ⟨0, 0, vv⟩) := by
      rw [hlabm]
      rcases (by omega : p'.1 = 0 ∨ p'.1 = 1) with hh | hh
      · have hp10 : p.1 = 1 := by omega
        rw [hh, hp10]
        exact deliver_sess_send0
      · have hp10 : p.1 = 0 := by omega
        rw [hh, hp10]
        exact deliver_sess_send1
    have hcountEq : (state (m + 1)).2.count (p'.1, p.1, 0, ⟨0, 0, vv⟩) =
        (state m).2.count (p'.1, p.1, 0, ⟨0, 0, vv⟩) + 1 :=
      sess_send_count_succ (hstep m) hdelm hlabm
    have hi_lt : (state m).2.count (p'.1, p.1, 0, ⟨0, 0, vv⟩) <
        (state (m + 1)).2.count (p'.1, p.1, 0, ⟨0, 0, vv⟩) := by
      rw [hcountEq]; omega
    have hFp : SessFacts M (sessPair.getD p.1 "") pSessAD.length := by
      rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hh | hh
      · rw [hh]
        exact (sessPair_facts hE).1
      · rw [hh]
        exact (sessPair_facts hE).2
    have hexp : ExpectedSend sessWiring (fun k => M.code (sessPair.getD k "")) state label t0 m
        p'.1 p.1 0 ⟨0, 0, vv⟩ := by
      refine ⟨hdelm, t'w, ht'w, ?_⟩
      obtain ⟨mm, qq, hst, hne, hins, hnewest, hfeeds⟩ := hwait
      rw [hp2] at hst hne hnewest
      have hins0 := hins
      rw [hp2] at hins0
      rw [hp2, hpc5, hFp.instrTake] at hins
      simp only [Option.some.injEq, Instr.take.injEq] at hins
      obtain ⟨hmm, hqq⟩ := hins
      refine ⟨mm, qq, hst, hne, hins0, ?_, hnewest, ?_⟩
      · rw [← hqq]
        exact hreg0
      · rw [← hqq, hp2, hreg0] at hfeeds
        exact hfeeds
    obtain ⟨hcrashExp, hnotLostExp⟩ := hexpected m p'.1 p.1 0 ⟨0, 0, vv⟩ ⟨p, hp, rfl, hp2⟩ hexp
    obtain ⟨t', ht'm, mm', hrec, hqid0⟩ : ∃ t', m + 1 ≤ t' ∧ ∃ mm',
        label t' p.1 = some (.env (.recv 0 mm')) ∧ mm'.qid = (⟨0, 0, vv⟩ : Msg).qid ∧
        mm'.payload = (⟨0, 0, vv⟩ : Msg).payload :=
      sess_duty_delivery hfairBuf hm hcrashExp (fun s hs => hcrashFree s hs p hp)
        hnotLostExp hcountEq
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
    exact hnoRecv t' mm' (le_trans hm (le_trans (Nat.le_succ m) ht'm)) (by rw [hp2]; exact hrec)
      ⟨⟨0, p.1, 0, 0⟩, hmem, rfl, hp2.symm, hqid0.1.symm⟩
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
