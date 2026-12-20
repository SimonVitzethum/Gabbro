module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessActEarly
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessActLate
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step classification at `p_guess` (the clauses used by the schedule
  adversaries): every step of machine A from an invariant state keeps the
  invariant; an acting step preserves the newest answer to question `0`,
  the message register except at the takes, and moves to the next address
  except at the stop; a receive preserves control, the ended flag, and
  except for its own question the newest answers.
-/

/-- An outside step at `p_guess` is a receive of context `0`, a crash or a
    write-back. -/
theorem outside_guess_class {hw : Hw} (hf : hw.faults = false) {s : State} (hs : RefCore s)
    {r : Step}
    (hOut : OutsideStep (Decl.ofText p_guess) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := guess_decl_outside
  have hqlab := guess_decl_qlabel
  have hpend : s.devPending = [] := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases r <;> simp only [OutsideStep, hout, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [hqlab] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨c, ev, hm, -⟩ := hOut.2
    rw [hpend] at hm
    cases hm

/-- Context `0` has started in an invariant state of `p_guess`. -/
theorem guess_started0 {u : CSys} (hu : InvGuess u) : u.ref.started 0 = true := by
  have h := hu.1.1 0
  rw [h]
  rfl

/-- Step classification at `p_guess`. -/
theorem guess_class {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvGuess u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_guess) (Decl.ofText p_guess) hw u e v) :
    InvGuess v ∧
    (∀ r vv d cell w rd, e = some (.act 0 r vv d cell w rd) →
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = pGuessD.length + 3 ∨ (u.ctl 0).pc = pGuessD.length + 6) ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = pGuessD.length + 17 ∧ (v.ctl 0).pc = pGuessD.length + 17))) ∧
    (∀ m, e = some (.env (.recv 0 m)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      (∀ q, q = m.qid → newestReceived v.ref 0 q = some m) ∧
      (∀ q, q ≠ m.qid → newestReceived v.ref 0 q = newestReceived u.ref 0 q)) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    have hC := CStep.act hfin hout hstarted hended hinstr hexec
    rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩
    · have hL := guess_act_class_early hf hc hu' (Or.inl hpc) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu' (Or.inr (Or.inl hpc)) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu' (Or.inr (Or.inr (Or.inl hpc))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu' (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc))))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu' (Or.inl hpc) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu' (Or.inr (Or.inl hpc)) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu' (Or.inr (Or.inr (Or.inl hpc))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu' (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
    · have hL := guess_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc)))))))) hC
      refine ⟨hL.1, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
  | env hout =>
    rcases outside_guess_class hf hcore hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl)
        (fun p hp => List.mem_append_left _ hp) (refCore_recv hcore hl hp), ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m' heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro q hq
          rw [hq]
          exact newestReceived_recv (s := u.ref) (c := 0) (m := m)
        · intro q hne
          exact newestReceived_recv_ne (fun h => hne h.symm)
    · refine ⟨?_, ?_, ?_⟩
      · exact invGuess_crash hu'
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
    · refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp)
        (refCore_writeBack hcore l), ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) ?_, ?_, ?_⟩
    · exact refCore_spec hcore 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS dsS scS
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
  | noise htouches =>
    refine ⟨invGuess_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) hcore, ?_, ?_⟩
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
