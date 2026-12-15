module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivActEarly
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivActLate
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Step classification at `p_priv`: every step of machine A from an invariant
  state keeps the invariant; an acting step preserves the newest answers,
  the message register except at the takes, and moves to the next address
  except at the stop; a receive, write-back, transient run and noise
  preserve the control and the ended flag and, except for a receive of the
  newest question, the newest answers.
-/

/-- An outside step at `p_priv` is a receive of context `0`, a crash or a
    write-back. -/
theorem outside_priv_class {hw : Hw} (hf : hw.faults = false) {s : State} (hs : RefCore s)
    {r : Step}
    (hOut : OutsideStep (Decl.ofText p_priv) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := priv_decl_outside
  have hqlab := priv_decl_qlabel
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

/-- Context `0` has started in an invariant state of `p_priv`. -/
theorem priv_started0 {u : CSys} (hu : InvPriv u) : u.ref.started 0 = true := by
  have h := hu.1.1 0
  rw [h]
  rfl

/-- Step classification at `p_priv`. -/
theorem priv_class {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u) {e : Option CEv} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u e v) :
    InvPriv v ∧
    (∀ r vv d cell w rd, e = some (.act 0 r vv d cell w rd) →
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
      newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
      newestReceived v.ref 0 2 = newestReceived u.ref 0 2 ∧
      u.ref.ended 0 = false ∧
      ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 11 ∨
        (u.ctl 0).pc = 14) ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 29 ∧ (v.ctl 0).pc = 29))) ∧
    (∀ m, e = some (.env (.recv 0 m)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      (∀ q, q = m.qid → newestReceived v.ref 0 q = some m) ∧
      (∀ q, q ≠ m.qid → newestReceived v.ref 0 q = newestReceived u.ref 0 q)) ∧
    (∀ l, e = some (.env (.writeBack l)) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
      newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
      newestReceived v.ref 0 2 = newestReceived u.ref 0 2) ∧
    (∀ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) → v.ctl = u.ctl ∧
      v.ref.ended 0 = u.ref.ended 0 ∧
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
      newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
      newestReceived v.ref 0 2 = newestReceived u.ref 0 2) ∧
    (∀ cell w, e = some (.noise cell w) → v.ctl = u.ctl ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
      newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
      newestReceived v.ref 0 2 = newestReceived u.ref 0 2) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hstarted0 : u.ref.started 0 = true := by
    rw [hcore.1]
    rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    have hC := CStep.act hfin hout hstarted hended hinstr hexec
    rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -, -, -, -⟩
    · have hL := priv_act_class_early hf hc hu' (Or.inl hpc) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu' (Or.inr (Or.inl hpc)) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu' (Or.inr (Or.inr (Or.inl hpc))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu' (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_early hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc)))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu' (Or.inl hpc) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu' (Or.inr (Or.inl hpc)) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu' (Or.inr (Or.inr (Or.inl hpc))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu' (Or.inr (Or.inr (Or.inr (Or.inl hpc)))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl hpc))))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl hpc)))))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl hpc))))))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · have hL := priv_act_class_late hf hc hu'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc))))))))))))))) hC
      refine ⟨hL.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact hL.2
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
  | env hfin hout =>
    rcases outside_priv_class hf hcore hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · subst hc0
      refine ⟨invPriv_of_ctl_received hu' rfl (fun c => rfl)
        (fun p hp => List.mem_append_left _ hp) (refCore_recv hcore hl hp), ?_, ?_, ?_, ?_, ?_⟩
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
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact invPriv_crash hu'
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · refine ⟨invPriv_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp)
        (refCore_writeBack hcore l), ?_, ?_, ?_, ?_, ?_⟩
      · intro r vv d cell w rd heq
        cases heq
      · intro m heq; cases heq
      · intro l' heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.writeBack.injEq] at heq
        obtain rfl := heq
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    have hc0 := started_eq_zero_core hcore hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨invPriv_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · exact refCore_spec hcore 0 pcS nS (hw.timingCell (u.ref.dom 0)) wS dsS scS
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
    · intro l heq; cases heq
    · intro c pc n cell w sc ds heq
      simp only [Option.some.injEq, CEv.spec.injEq] at heq
      obtain ⟨-, -, -, -, -, -, -⟩ := heq
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · intro cell w heq; cases heq
  | noise hfin htouches =>
    refine ⟨invPriv_of_ctl_received hu' rfl (fun c => rfl) (fun p hp => hp) hcore, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro r vv d cell w rd heq
      cases heq
    · intro m heq; cases heq
    · intro l heq; cases heq
    · intro c pc n cell w sc ds heq; cases heq
    · intro cell w heq
      simp only [Option.some.injEq, CEv.noise.injEq] at heq
      obtain ⟨-, -⟩ := heq
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
