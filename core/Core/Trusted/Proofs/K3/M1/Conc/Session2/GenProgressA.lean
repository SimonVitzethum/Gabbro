module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenSecureProbA
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Progress over machine A for the generalised session body (assignment K3-W5
  r4): on a fair infinite run, context `0` synchronises (asks, or sends -- at
  the head address the send with the send first) within four of its own acts
  after the last fault, glitch and crash. Between its acts only receives,
  transient runs and noise occur and none of them changes its address; its
  acts advance the address one body line on (the jump back to the loop head),
  so at most three further acts reach a send from any address.
-/

/-- An acting step from a generalised invariant state is the instruction at
    its address, with its visibility. -/
theorem act_form_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act c r vv d cell w rd)) :
    c = 0 ∧ (((u.ctl 0).pc = base ∧ r = some (.ask 0 0) ∧ vv = true) ∨
      ((u.ctl 0).pc = base ∧ (∃ vv2, r = some (.send 0 ⟨0, 0, vv2⟩ 0 false none)) ∧
        vv = true) ∨
      ((u.ctl 0).pc = base + 1 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 2 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = base + 3 ∧ (∃ vv2, r = some (.send 0 ⟨0, 0, vv2⟩ 0 false none)) ∧
        vv = true) ∨
      ((u.ctl 0).pc = base + 4 ∧ r = none ∧ vv = false)) := by
  obtain ⟨-, hev, -⟩ := cstep_sessGen_class F hf hc hu hs
  rw [he] at hev
  rcases hev with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase |
    hcase | hcase
  · obtain ⟨_, _, _, h1, hpc, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inl ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨vv2, _, _, _, h1, hpc, -, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inl ⟨hpc, ⟨vv2, hr⟩, hvv⟩)⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩))⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hr, hvv⟩)))⟩
  · obtain ⟨vv2, _, _, _, h1, hpc, -⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, ⟨vv2, hr⟩, hvv⟩))))⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, hr, hvv⟩))))⟩
  · obtain ⟨_, h1, -, -⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · simp only [Option.some.injEq, reduceCtorEq] at hcase
  · obtain ⟨_, h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1
  · obtain ⟨_, _, h1⟩ := hcase
    simp only [Option.some.injEq, reduceCtorEq] at h1

/-- The address after an acting step of context `0` in the generalised
    session body. -/
theorem act_pc_next_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act 0 r vv d cell w rd)) :
    ((u.ctl 0).pc = base → (v.ctl 0).pc = base + 1) ∧
    ((u.ctl 0).pc = base + 1 → (v.ctl 0).pc = base + 2) ∧
    ((u.ctl 0).pc = base + 2 → (v.ctl 0).pc = base + 3) ∧
    ((u.ctl 0).pc = base + 3 → (v.ctl 0).pc = base + 4) ∧
    ((u.ctl 0).pc = base + 4 → (v.ctl 0).pc = base + 1) := by
  have haj := ctl_atJoin_fields hu.2.2.2.1.2.2.2.2.2.2.2.1 (M.code txt)
  obtain ⟨-, hform⟩ := act_form_sessGen F hf hc hu hs he
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := sessGen_ctx_eq_zero hu hstarted
    subst hc0
    obtain (⟨hpc, hi⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hinstr
    · by_cases ho : outFirst = true
      · subst ho
        simp only [↓reduceIte] at hi
        subst hi
        cases hexec
        refine ⟨fun _ => ?_, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega⟩
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
        rw [haj.1, hpc]
      · have hf2 : outFirst = false := by
          simp only [Bool.not_eq_true] at ho
          exact ho
        subst hf2
        simp only [Bool.false_eq_true, ↓reduceIte] at hi
        subst hi
        cases hexec
        refine ⟨fun _ => ?_, fun hbad => by omega, fun hbad => by omega,
          fun hbad => by omega, fun hbad => by omega⟩
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
        rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega, fun _ => ?_, fun hbad => by omega,
        fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega, fun hbad => by omega, fun _ => ?_,
        fun hbad => by omega, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun _ => ?_, fun hbad => by omega⟩
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
      rw [haj.1, hpc]
    · cases hexec
      refine ⟨fun hbad => by omega, fun hbad => by omega, fun hbad => by omega,
        fun hbad => by omega, fun _ => rfl⟩
  | env houtStep =>
    simp only [Option.some.injEq, reduceCtorEq] at he
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    simp only [Option.some.injEq, reduceCtorEq] at he
  | noise htouches =>
    simp only [Option.some.injEq, reduceCtorEq] at he
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- A step that is not an act of context `0` and not a crash does not move its
    address, in the generalised session body. -/
theorem pc_preserved_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) {e : Option CEv} {v : CSys}
    (hs : CStep (M.code txt) (M.decl txt) h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 0 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := sessGen_ctx_eq_zero hu hstarted
    subst hc0
    exact absurd rfl (hnoact _ _ _ _ _ _)
  | env houtStep =>
    rcases outsideStep_sessGen_class F hf hu.1 houtStep with
      (⟨c, m, rfl, hc0, -, -⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      rfl
    · exact absurd rfl hnocrash
    · rfl
  | spec hfin hout hstarted hended hpcEq hwin htrans => rfl
  | noise htouches => rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Context `0` is enabled in every generalised invariant state. -/
theorem enabled_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : SessGenInv outFirst base u) : Enabled (M.code txt) (M.decl txt) h u 0 := by
  obtain (hpc | hpc | hpc | hpc | hpc) := hu.2.1
  · by_cases ho : outFirst = true
    · subst ho
      obtain ⟨vv, d, cell, w, v, hstep, -, -, -⟩ := send1_step_sessGen F hf hc hu hpc
      exact ⟨some (.send 0 ⟨0, 0, vv⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
    · have hf2 : outFirst = false := by
        simp only [Bool.not_eq_true] at ho
        exact ho
      subst hf2
      obtain ⟨d, cell, w, v, hstep, -, -⟩ := ask_step_sessGen F hu hpc
      exact ⟨some (.ask 0 0), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := take_step_sessGen F hf hc hu hpc
    exact ⟨none, false, d, cell, w, true, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := msgPayload_step_sessGen F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨vv, d, cell, w, v, hstep, -, -, -⟩ := send_step_sessGen F hf hc hu hpc
    exact ⟨some (.send 0 ⟨0, 0, vv⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump_step_sessGen F hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩

/-- The next act of a fair infinite run of the generalised session body, at
    the address the run stood at. -/
theorem next_act_pc_sessGen {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {state : Nat → CSys} {label : Nat → Option CEv}
    (hinf : IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label)
    (hfair : FairRun (M.code txt) (M.decl txt) h state label)
    (hinv_all : ∀ m, SessGenInv outFirst base (state m))
    (henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code txt) (M.decl txt) h (state m) 0)
    {N : Nat} (hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash)) :
    ∀ (a : Nat), N ≤ a → ∃ m, a ≤ m ∧ ActsAt label m 0 ∧
      ((state m).ctl 0).pc = ((state a).ctl 0).pc := by
  intro a haN
  have hex : ∃ m, a ≤ m ∧ ActsAt label m 0 := hfair 0 henabled a
  classical
  set m := Nat.find hex with hmdef
  have hm : a ≤ m ∧ ActsAt label m 0 := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, ?_⟩
  have hle : a ≤ m := hm.1
  have hpres : ∀ b, a ≤ b → b ≤ m → ((state b).ctl 0).pc = ((state a).ctl 0).pc := by
    intro b hab hbm
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have hsteppc : ((state (b + 1)).ctl 0).pc = ((state b).ctl 0).pc := by
        rcases hinf.2 b with hstep | ⟨-, hwait⟩
        · have hnoact : ∀ r vv d cell w rd,
              label b ≠ some (.act 0 r vv d cell w rd) := by
            intro r vv d cell w rd heq
            have hlt : b < Nat.find hex := by
              rw [← hmdef]
              omega
            exact Nat.find_min hex hlt ⟨by omega, ⟨r, vv, d, cell, w, rd, heq⟩⟩
          exact pc_preserved_sessGen F hf hc (hinv_all b) hstep hnoact
            (hcrash b (by omega))
        · rw [hwait]
      rw [hsteppc]
      exact ih (by omega)
  exact hpres m hle (Nat.le_refl m)

/-- Progress over A for the generalised session body: on a fair infinite run,
    context `0` advances within four acts after the last fault, glitch and
    crash. -/
theorem k3m1_sessGenFam_progresses {M : CodeModel} {txt : String} {base : Nat} {outFirst : Bool}
    (F : SessGenFacts outFirst base M txt)
    (hff : ∀ h, M.rowsHold txt h → h.faults = false ∧ h.cpuFaults = false)
    {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) :
    ∀ state label, IsInfRun (M.code txt) (M.decl txt) h (M.init txt) state label →
      FairRun (M.code txt) (M.decl txt) h state label →
      M.Progresses txt state label := by
  obtain ⟨hf, -⟩ := hff h hrows
  intro state label hinf hfair htail n c hstarted _ _ _
  obtain ⟨N, hN⟩ := htail
  have hinv_all : ∀ m, SessGenInv outFirst base (state m) := by
    intro m
    induction m with
    | zero =>
      rw [hinf.1]
      exact sessGenInv_init F
    | succ m ih =>
      rcases hinf.2 m with hstep | ⟨-, hwait⟩
      · exact (cstep_sessGen_class F hf hcpu ih hstep).1
      · rw [hwait]
        exact ih
  have hc0 : c = 0 := sessGen_ctx_eq_zero (hinv_all n) hstarted
  subst hc0
  have henabled : ∀ n0, ∃ m, n0 ≤ m ∧ Enabled (M.code txt) (M.decl txt) h (state m) 0 :=
    fun n0 => ⟨n0, Nat.le_refl n0, enabled_sessGen F hf hcpu (hinv_all n0)⟩
  have hcrash : ∀ k, N ≤ k → label k ≠ some (.env .crash) :=
    fun k hk => (hN k hk).2.2
  set a := max n N with hadef
  have hna : n ≤ a := Nat.le_max_left n N
  have hNa : N ≤ a := Nat.le_max_right n N
  obtain ⟨m1, ham1, hact1, hpc1⟩ :=
    next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash a hNa
  obtain ⟨r1, vv1, d1, cell1, w1, _rd1, hlab1⟩ := hact1
  have hstep1 : CStep (M.code txt) (M.decl txt) h (state m1)
      (some (.act 0 r1 vv1 d1 cell1 w1 _rd1)) (state (m1 + 1)) := by
    rcases hinf.2 m1 with hstep | ⟨hwait, -⟩
    · rwa [hlab1] at hstep
    · rw [hwait] at hlab1
      cases hlab1
  have hpcnext1 := act_pc_next_sessGen F hf hcpu (hinv_all m1) hstep1 rfl
  obtain ⟨-, hform1⟩ := act_form_sessGen F hf hcpu (hinv_all m1) hstep1 rfl
  rw [hpc1] at hform1
  have hpcamax : ((state a).ctl 0).pc = base ∨ ((state a).ctl 0).pc = base + 1 ∨
      ((state a).ctl 0).pc = base + 2 ∨ ((state a).ctl 0).pc = base + 3 ∨
      ((state a).ctl 0).pc = base + 4 := (hinv_all a).2.1
  rcases hform1 with ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, ⟨vv2, hr1⟩, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩ |
    ⟨hpcA, hr1, hvv1⟩ | ⟨hpcA, ⟨vv2, hr1⟩, hvv1⟩ | ⟨hpcA, hr1, hvv1⟩
  · subst hr1
    subst hvv1
    exact ⟨m1, Nat.le_trans hna ham1, Or.inl (Or.inl ⟨.ask 0 0, true, d1, cell1, w1,
      _rd1, hlab1, rfl, True.intro⟩)⟩
  · subst hr1
    subst hvv1
    exact ⟨m1, Nat.le_trans hna ham1, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, vv2⟩ 0 false none,
      true, d1, cell1, w1, _rd1, hlab1, rfl, True.intro⟩)⟩
  · obtain ⟨m2, ham2, hact2, hpc2⟩ :=
      next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash (m1 + 1) (by omega)
    obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hact2
    have hstep2 : CStep (M.code txt) (M.decl txt) h (state m2)
        (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
      rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
      · rwa [hlab2] at hstep
      · rw [hwait] at hlab2
        cases hlab2
    have hpcnext2 := act_pc_next_sessGen F hf hcpu (hinv_all m2) hstep2 rfl
    have hpcA1 : ((state m1).ctl 0).pc = base + 1 := by
      rw [hpc1]
      exact hpcA
    have hpcB : ((state m2).ctl 0).pc = base + 2 := by
      rw [hpc2, hpcnext1.2.1 hpcA1]
    obtain ⟨m3, ham3, hact3, hpc3⟩ :=
      next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash (m2 + 1) (by omega)
    obtain ⟨r3, vv3, d3, cell3, w3, _rd3, hlab3⟩ := hact3
    have hstep3 : CStep (M.code txt) (M.decl txt) h (state m3)
        (some (.act 0 r3 vv3 d3 cell3 w3 _rd3)) (state (m3 + 1)) := by
      rcases hinf.2 m3 with hstep | ⟨hwait, -⟩
      · rwa [hlab3] at hstep
      · rw [hwait] at hlab3
        cases hlab3
    have hpcC : ((state m3).ctl 0).pc = base + 3 := by
      rw [hpc3, hpcnext2.2.2.1 hpcB]
    obtain ⟨-, hform3⟩ := act_form_sessGen F hf hcpu (hinv_all m3) hstep3 rfl
    rw [hpcC] at hform3
    rcases hform3 with ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ |
      ⟨-, ⟨vv4, hr3⟩, hvv3⟩ | ⟨hbad, -, -⟩
    · omega
    · omega
    · omega
    · omega
    · subst hr3
      subst hvv3
      exact ⟨m3, by omega, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, vv4⟩ 0 false none, true, d3,
        cell3, w3, _rd3, hlab3, rfl, True.intro⟩)⟩
    · omega
  · obtain ⟨m2, ham2, hact2, hpc2⟩ :=
      next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash (m1 + 1) (by omega)
    obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hact2
    have hstep2 : CStep (M.code txt) (M.decl txt) h (state m2)
        (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
      rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
      · rwa [hlab2] at hstep
      · rw [hwait] at hlab2
        cases hlab2
    have hpcA1 : ((state m1).ctl 0).pc = base + 2 := by
      rw [hpc1]
      exact hpcA
    have hpcB : ((state m2).ctl 0).pc = base + 3 := by
      rw [hpc2, hpcnext1.2.2.1 hpcA1]
    obtain ⟨-, hform2⟩ := act_form_sessGen F hf hcpu (hinv_all m2) hstep2 rfl
    rw [hpcB] at hform2
    rcases hform2 with ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ |
      ⟨-, ⟨vv3, hr2⟩, hvv2⟩ | ⟨hbad, -, -⟩
    · omega
    · omega
    · omega
    · omega
    · subst hr2
      subst hvv2
      exact ⟨m2, by omega, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, vv3⟩ 0 false none, true, d2,
        cell2, w2, _rd2, hlab2, rfl, True.intro⟩)⟩
    · omega
  · subst hr1
    subst hvv1
    exact ⟨m1, Nat.le_trans hna ham1, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, vv2⟩ 0 false none,
      true, d1, cell1, w1, _rd1, hlab1, rfl, True.intro⟩)⟩
  · obtain ⟨m2, ham2, hact2, hpc2⟩ :=
      next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash (m1 + 1) (by omega)
    obtain ⟨r2, vv2, d2, cell2, w2, _rd2, hlab2⟩ := hact2
    have hstep2 : CStep (M.code txt) (M.decl txt) h (state m2)
        (some (.act 0 r2 vv2 d2 cell2 w2 _rd2)) (state (m2 + 1)) := by
      rcases hinf.2 m2 with hstep | ⟨hwait, -⟩
      · rwa [hlab2] at hstep
      · rw [hwait] at hlab2
        cases hlab2
    have hpcnext2 := act_pc_next_sessGen F hf hcpu (hinv_all m2) hstep2 rfl
    have hpcA1 : ((state m1).ctl 0).pc = base + 4 := by
      rw [hpc1]
      exact hpcA
    have hpcB : ((state m2).ctl 0).pc = base + 1 := by
      rw [hpc2, hpcnext1.2.2.2.2 hpcA1]
    obtain ⟨m3, ham3, hact3, hpc3⟩ :=
      next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash (m2 + 1) (by omega)
    obtain ⟨r3, vv3, d3, cell3, w3, _rd3, hlab3⟩ := hact3
    have hstep3 : CStep (M.code txt) (M.decl txt) h (state m3)
        (some (.act 0 r3 vv3 d3 cell3 w3 _rd3)) (state (m3 + 1)) := by
      rcases hinf.2 m3 with hstep | ⟨hwait, -⟩
      · rwa [hlab3] at hstep
      · rw [hwait] at hlab3
        cases hlab3
    have hpcnext3 := act_pc_next_sessGen F hf hcpu (hinv_all m3) hstep3 rfl
    have hpcC : ((state m3).ctl 0).pc = base + 2 := by
      rw [hpc3, hpcnext2.2.1 hpcB]
    obtain ⟨m4, ham4, hact4, hpc4⟩ :=
      next_act_pc_sessGen F hf hcpu hinf hfair hinv_all henabled hcrash (m3 + 1) (by omega)
    obtain ⟨r4, vv4, d4, cell4, w4, _rd4, hlab4⟩ := hact4
    have hstep4 : CStep (M.code txt) (M.decl txt) h (state m4)
        (some (.act 0 r4 vv4 d4 cell4 w4 _rd4)) (state (m4 + 1)) := by
      rcases hinf.2 m4 with hstep | ⟨hwait, -⟩
      · rwa [hlab4] at hstep
      · rw [hwait] at hlab4
        cases hlab4
    have hpcD : ((state m4).ctl 0).pc = base + 3 := by
      rw [hpc4, hpcnext3.2.2.1 hpcC]
    obtain ⟨-, hform4⟩ := act_form_sessGen F hf hcpu (hinv_all m4) hstep4 rfl
    rw [hpcD] at hform4
    rcases hform4 with ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ |
      ⟨-, ⟨vv5, hr4⟩, hvv4⟩ | ⟨hbad, -, -⟩
    · omega
    · omega
    · omega
    · omega
    · subst hr4
      subst hvv4
      exact ⟨m4, by omega, Or.inl (Or.inl ⟨.send 0 ⟨0, 0, vv5⟩ 0 false none, true, d4,
        cell4, w4, _rd4, hlab4, rfl, True.intro⟩)⟩
    · omega

/-- Progress over A at `p_sessC`, for a model elaborating by `elaborateText`. -/
theorem k3m1_sessC_progresses {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.cpuFaults = false →
    ∀ state label, IsInfRun (M.code p_sessC) (M.decl p_sessC) h (M.init p_sessC)
        state label →
      FairRun (M.code p_sessC) (M.decl p_sessC) h state label →
      M.Progresses p_sessC state label :=
  fun h hrows hcpu => k3m1_sessGenFam_progresses (sessGenFacts_p_sessC hE)
    (fun h hr => pSessC_rowsHold_faultfree hE hr) hrows hcpu

end Gabbro.Core.Goal.M1.Session2
