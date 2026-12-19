module

public import Core.Trusted.Proofs.K3.RefinesAPos

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Satisfiability of the middle-step forms on A (`midCan`): a write-back and an arriving answer
  standing inside the sending unit of `p0`, and the relational point itself — one step standing
  in the unit of each of two open contexts at once, on a small abstract machine.
-/

/-- The write-back step of machine A at `p0` exists when the hardware crashes: the outside step
    applies to the reference state, the controls are kept, and the invariant stands. -/
theorem writeBack_step_exists {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hcr : h.crashes = true) {u : CSys} (hu : P0Inv u) {x : Nat} :
    ∃ v, (impl M0 p0 h).step u (some (.env (.writeBack x), false)) v ∧
      v = ⟨Step.apply u.ref (.writeBack x), afterOutside (M0.code p0) (.writeBack x) u.ctl,
        u.uarch, u.timeline⟩ ∧ P0Inv v := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  have hstepC := CStep.env (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (show OutsideStep (M0.decl p0) hw' hw'.confined hw'.faults hw'.crashes u.ref
      (.writeBack x) from hcr)
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, rfl, ?_⟩
  · have hun : CEv.untimed (.env (.writeBack x)) = .env (.writeBack x) := rfl
    have hro : readsOthers (M0.code p0) u (.env (.writeBack x)) = false := rfl
    simp only [Option.map_some, hun, hro]
    rfl
  · exact (cstep_p0_class hf' hc' hu hstepC).1

/-- Satisfiable: a unit of machine A with an interspersed write-back step — the send, the
    write-back of a dirty word and the jump group as one unit with the send as its visible
    step, under fault-free hardware that crashes (rows `7` and `3` of `p0` set only the fault
    fields, so the crashing variant still holds the rows). -/
theorem impl_mid_writeBack_unit_erfuellbar :
    ∃ h t, M0.rowsHold p0 h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.crashes = true ∧
      IsUnit (impl M0 p0 h) 0 (M0.init p0)
        [some sendLabel, some (.env (.writeBack 0), false), some jumpLabel] t := by
  obtain ⟨h0, hrows, -, -, -, -⟩ := p0_counter_hw
  obtain ⟨hf0, hc0⟩ := p0_rowsHold_faultfree hrows
  set h : Hw := { h0 with crashes := true } with hhdef
  have hf : h.faults = false := hf0
  have hc : h.cpuFaults = false := hc0
  have hcr : h.crashes = true := rfl
  have hrowsH : M0.rowsHold p0 h := by
    refine ⟨?_, hrows.2.1, ?_⟩
    · intro i hi
      rw [p0_rowsOf] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · show h.cpuFaults = false
        exact hc
      · show h.faults = false
        exact hf
      · show h.imageIntact = true
        have h18 : (18 : Nat) ∈ M0.rowsOf p0 := by
          rw [p0_rowsOf]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact hrows.1 18 h18
      · have h19 : (19 : Nat) ∈ M0.rowsOf p0 := by
          rw [p0_rowsOf]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        exact hrows.1 19 h19
    · show h.blindHost = ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false
      exact (hrows.2.2)
  have hpc0 : ((M0.init p0).ctl 0).pc = 4 := by
    show ((M0.init p0).ctl 0).pc = 4
    show (Ctl.init (M0.code p0) 0).pc = 4
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨s1, hstep1, hpc1, hinv1, -⟩ := send_step_exists hf hc p0Inv_init hpc0
  obtain ⟨s2, hstep2, hs2eq, hinv2⟩ := writeBack_step_exists hf hc hcr hinv1 (x := 0)
  have hpc2 : (s2.ctl 0).pc = 5 := by
    rw [hs2eq]
    exact hpc1
  obtain ⟨s3, hstep3, hpc3, hinv3, -⟩ := jump_step_exists hf hc hinv2 hpc2
  have hup1 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) (M0.init p0) [some sendLabel] s1 1 :=
    UnitPath.cons hstep1 (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil s1)
  have hcontribWB : (if (impl M0 p0 h).visible (some (.env (.writeBack 0), false)) &&
      !((impl M0 p0 h).midCan s1 (some (.env (.writeBack 0), false)) 0) then 1 else 0) = 0 := by
    rw [impl_visible_writeBack, impl_mid_writeBack_pc1 hf hc hinv1 hpc1]
    rfl
  have hup2 := UnitPath.append_step hup1 hstep2
    (show unitPred h 0 s1 (some (.env (.writeBack 0), false)) from
      Or.inr ⟨impl_actor_writeBack,
        Or.inr (Or.inr (Or.inr (impl_mid_writeBack_pc1 hf hc hinv1 hpc1)))⟩)
  have hup2 := hcontribWB ▸ hup2
  have hcontribJump : (if (impl M0 p0 h).visible (some jumpLabel) &&
      !((impl M0 p0 h).midCan s2 (some jumpLabel) 0) then 1 else 0) = 0 := rfl
  have hup3 := UnitPath.append_step hup2 hstep3
    (show unitPred h 0 s2 (some jumpLabel) from
      Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
  have hup3 := hcontribJump ▸ hup3
  exact ⟨h, s3, hrowsH, hf, hc, hcr, List.cons_ne_nil _ _, ⟨1, hup3, le_refl 1⟩,
    done_p0 hf hc hinv3 hpc3⟩

/-- Satisfiable: a unit of machine A with an interspersed arriving answer that no instruction
    reachable from the jump reads — the send, the receive and the jump group as one unit with
    the send as its visible step. -/
theorem impl_mid_recv_unit_erfuellbar :
    ∃ h t, M0.rowsHold p0 h ∧
      IsUnit (impl M0 p0 h) 0 (M0.init p0)
        [some sendLabel, some (recvLabel ⟨0, 0, 0⟩), some jumpLabel] t := by
  obtain ⟨h, hrows, -, -, -, -⟩ := p0_counter_hw
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hpc0 : ((M0.init p0).ctl 0).pc = 4 := by
    show ((M0.init p0).ctl 0).pc = 4
    show (Ctl.init (M0.code p0) 0).pc = 4
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨s1, hstep1, hpc1, hinv1, -⟩ := send_step_exists hf hc p0Inv_init hpc0
  have hrec1 : (s1.ref.received.filter fun p => decide (p.1 = 0)).length = 0 := by
    obtain ⟨e', w, hcs, hl⟩ := hstep1
    cases hcs with
    | act hfin hout hstarted hended hinstr hexec =>
      obtain ⟨-, rfl⟩ | ⟨hpc4, rfl⟩ := p0_code_instr_cases _ _ hinstr
      · cases hexec
        rfl
      · rename_i c1 _ _
        have hc0 : c1 = 0 := by
          have hdec : decide (c1 = 0) = true := by
            rw [← p0Inv_init.1.1 c1]
            exact hstarted
          simp only [decide_eq_true_eq] at hdec
          exact hdec
        subst hc0
        rw [hpc0] at hpc4
        cases hpc4
    | env => cases hl
    | spec => cases hl
    | noise => cases hl
    | glitch => cases hl
  obtain ⟨s2, hstep2, hs2eq, hinv2⟩ :=
    recv_step_exists hf hc hinv1 (m := ⟨0, 0, 0⟩) rfl (show (0 : Nat) < 2 ^ 64 by omega)
  have hpc2 : (s2.ctl 0).pc = 5 := by
    rw [hs2eq]
    exact hpc1
  obtain ⟨s3, hstep3, hpc3, hinv3, -⟩ := jump_step_exists hf hc hinv2 hpc2
  have hup1 : UnitPath (impl M0 p0 h) 0 (unitPred h 0) (M0.init p0) [some sendLabel] s1 1 :=
    UnitPath.cons hstep1 (Or.inl ⟨impl_actor_send, impl_error_send⟩) (.nil s1)
  have hcontribRecv : (if (impl M0 p0 h).visible (some (recvLabel ⟨0, 0, 0⟩)) &&
      !((impl M0 p0 h).midCan s1 (some (recvLabel ⟨0, 0, 0⟩)) 0) then 1 else 0) = 0 := by
    have hvis : (impl M0 p0 h).visible (some (recvLabel ⟨0, 0, 0⟩)) = true :=
      impl_visible_recv
    rw [hvis, impl_mid_recv_pc1 hf hc hinv1 hpc1 hrec1]
    rfl
  have hup2 := UnitPath.append_step hup1 hstep2
    (show unitPred h 0 s1 (some (recvLabel ⟨0, 0, 0⟩)) from
      Or.inr ⟨impl_actor_recv,
        Or.inr (Or.inr (Or.inr (impl_mid_recv_pc1 hf hc hinv1 hpc1 hrec1)))⟩)
  have hup2 := hcontribRecv ▸ hup2
  have hcontribJump : (if (impl M0 p0 h).visible (some jumpLabel) &&
      !((impl M0 p0 h).midCan s2 (some jumpLabel) 0) then 1 else 0) = 0 := rfl
  have hup3 := UnitPath.append_step hup2 hstep3
    (show unitPred h 0 s2 (some jumpLabel) from
      Or.inl ⟨impl_actor_jump, impl_error_jump⟩)
  have hup3 := hcontribJump ▸ hup3
  exact ⟨h, s3, hrows, List.cons_ne_nil _ _, ⟨1, hup3, le_refl 1⟩,
    done_p0 hf hc hinv3 hpc3⟩

/-- A two-label machine: one environment step that may stand in the unit of context `0` and in
    the unit of context `1` from the same state. -/
def twoCtxImpl : IdealRun.Impl where
  State := Nat
  Label := Nat
  step a l b := a = 0 ∧ l = some 0 ∧ b = 1
  actor _ _ := none
  visible _ := true
  error _ := false
  midCan _ l c := decide (l = some 0 ∧ (c = 0 ∨ c = 1))

/-- Satisfiable, relationally: the same step stands in the unit of each of two open contexts. -/
theorem twoCtx_mid_erfuellbar :
    IsUnit twoCtxImpl 0 (0 : Nat) [some (0 : Nat)] (1 : Nat) ∧
      IsUnit twoCtxImpl 1 (0 : Nat) [some (0 : Nat)] (1 : Nat) := by
  have hdone : ∀ c, Done twoCtxImpl c (1 : Nat) := by
    intro c l u hs _
    obtain ⟨h1, -, -⟩ := hs
    cases h1
  have hunit : ∀ c, c = 0 ∨ c = 1 →
      IsUnit twoCtxImpl c (0 : Nat) [some (0 : Nat)] (1 : Nat) := by
    intro c hc
    have hmid : twoCtxImpl.midCan (0 : Nat) (some (0 : Nat)) c = true := by
      show decide (some (0 : Nat) = some (0 : Nat) ∧ (c = 0 ∨ c = 1)) = true
      rw [decide_eq_true_eq]
      exact ⟨rfl, hc⟩
    have hcontrib : (if twoCtxImpl.visible (some (0 : Nat)) &&
        !twoCtxImpl.midCan (0 : Nat) (some (0 : Nat)) c then 1 else 0) = 0 := by
      rw [hmid]
      rfl
    have hup : UnitPath twoCtxImpl c
        (fun s l => twoCtxImpl.actor s l = some c ∧ twoCtxImpl.error l = false ∨
          twoCtxImpl.actor s l = none ∧ (twoCtxImpl.error l = true ∨
            twoCtxImpl.probe l = some c ∨ twoCtxImpl.peek l = true ∨
            twoCtxImpl.midCan s l c = true)) (0 : Nat) [some (0 : Nat)] (1 : Nat) 0 := by
      have hnil : UnitPath twoCtxImpl c
          (fun s l => twoCtxImpl.actor s l = some c ∧ twoCtxImpl.error l = false ∨
            twoCtxImpl.actor s l = none ∧ (twoCtxImpl.error l = true ∨
              twoCtxImpl.probe l = some c ∨ twoCtxImpl.peek l = true ∨
              twoCtxImpl.midCan s l c = true)) (1 : Nat) [] (1 : Nat) 0 :=
        UnitPath.nil (M := twoCtxImpl) (c := c)
          (P := fun s l => twoCtxImpl.actor s l = some c ∧ twoCtxImpl.error l = false ∨
            twoCtxImpl.actor s l = none ∧ (twoCtxImpl.error l = true ∨
              twoCtxImpl.probe l = some c ∨ twoCtxImpl.peek l = true ∨
              twoCtxImpl.midCan s l c = true)) (1 : Nat)
      have h := UnitPath.cons (show twoCtxImpl.step (0 : Nat) (some (0 : Nat)) (1 : Nat) from
          ⟨rfl, rfl, rfl⟩)
        (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩) hnil
      rw [hcontrib] at h
      exact h
    exact ⟨List.cons_ne_nil _ _, ⟨0, hup, Nat.zero_le 1⟩, hdone c⟩
  exact ⟨hunit 0 (Or.inl rfl), hunit 1 (Or.inr rfl)⟩

end Gabbro.Core.Goal
