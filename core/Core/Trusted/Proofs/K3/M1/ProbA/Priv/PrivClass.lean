module

public import Core.Trusted.Proofs.K3.M1.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.ProbA.EndsInv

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

/-- A received answer in a core state carries a word payload. -/
theorem priv_refCore_payload_lt {s : State} (hs : RefCore s) {m : Msg}
    (hm : (0, m) ∈ s.received) : m.payload < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17, _, _⟩ := hs
  exact (h17 (0, m) hm).2.2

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
      ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 7 ∨
        (u.ctl 0).pc = 10) ∧
      ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 15 ∧ (v.ctl 0).pc = 15))) ∧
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
    rcases hphase with ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ | ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, hm, hend, -⟩
    · -- ask at `3` to `4`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, hm, hend, True.intro⟩)⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- take at `4` to `5`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((4 : Nat) = 3) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 = 0 := hreg0
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, ?_, hend, True.intro⟩))⟩, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 0)) 1 = none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 0)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg0A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inr (Or.inl hpc), Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- message payload at `5` to `6`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h4, h5, h6, hm, hend, True.intro⟩)))⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 2)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 2 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hm with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact priv_refCore_payload_lt hcore hmem
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- ask at `6` to `7`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
        show ¬((6 : Nat) = 5) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, hm, hend,
          True.intro⟩))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- take at `7` to `8`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
        show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 = 0 := hreg0
      have hreg1A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 = 0 := hreg1
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h4, h5, h6, ?_, hend,
          True.intro⟩)))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hnone] at h2; exact h2)
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 2 = m'.payload % 2 ^ 64
          rw [h2, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 1)) 1 = none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 1)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg1A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inr (Or.inr (Or.inl hpc)),
          Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- message payload at `8` to `9`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
        show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
        show ¬((8 : Nat) = 7) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, ?_, h4, h5, h6, hm,
          hend, True.intro⟩))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 3)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 3 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hm with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact priv_refCore_payload_lt hcore hmem
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- ask at `9` to `10`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
        show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
        show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5,
          h6, hm, hend, True.intro⟩)))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- take at `10` to `11`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
        show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
        show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
        show ¬((10 : Nat) = 9) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg1A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 = 0 := hreg1
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, ?_,
          h4, h5, h6, ?_, hend, True.intro⟩))))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · exact Or.inl (by rw [hnone] at h3; exact h3)
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 3 = m'.payload % 2 ^ 64
          rw [h3, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2)) 1 = none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧
            m.qid = ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2
        rw [updAtSelf]
        cases hnew : newestReceived u.ref 0 ((u.ctl 0).reg 2) with
        | none => exact Or.inl hnew
        | some m =>
          exact Or.inr ⟨m, hnew, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inr (Or.inr (Or.inr hpc)),
          Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- message payload at `11` to `12`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
        show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
        show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
        show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2,
          h3, ?_, h5, h6, hm, hend, True.intro⟩)))))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 4)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 4)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4
            ((((u.ctl 0).atJoin (elaborateText p_priv)).msg 1).elim 0 Msg.payload % 2 ^ 64) 4 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        rw [updAtSelf]
        show (((u.ctl 0).msg 1).elim 0 Msg.payload) % 2 ^ 64 =
          ((u.ctl 0).msg 1).elim 0 Msg.payload
        cases hmsg1 : (u.ctl 0).msg 1 with
        | none => rfl
        | some m =>
          rw [Nat.mod_eq_of_lt]
          rcases hm with hnone | ⟨m', hm', hmem, -⟩
          · rw [hmsg1] at hnone
            cases hnone
          · obtain rfl : m' = m := by
              rw [hmsg1] at hm'
              simp only [Option.some.injEq] at hm'
              exact hm'.symm
            exact priv_refCore_payload_lt hcore hmem
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- lor at `12` to `13`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
        show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
        show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
        show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨?_, h2, h3, h4, ?_, h6, hm, hend, True.intro⟩))))))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.lor (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4)) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.lor (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4)) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 5)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · rfl
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- land at `13` to `14`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
        show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
        show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
        show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨?_, h2, h3, h4, h5, ?_, hm, hend, True.intro⟩)))))))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 6)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 6)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · rfl
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- send at `14` to `15`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((14 : Nat) = 3) by omega, show ¬((14 : Nat) = 4) by omega,
        show ¬((14 : Nat) = 5) by omega, show ¬((14 : Nat) = 6) by omega,
        show ¬((14 : Nat) = 7) by omega, show ¬((14 : Nat) = 8) by omega,
        show ¬((14 : Nat) = 9) by omega, show ¬((14 : Nat) = 10) by omega,
        show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega,
        show ¬((14 : Nat) = 13) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, hm, hend, True.intro⟩))))))))))))⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false
      · exact congrArg (· + 1) hpc
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · -- stop at `15` to ended
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((15 : Nat) = 3) by omega, show ¬((15 : Nat) = 4) by omega,
        show ¬((15 : Nat) = 5) by omega, show ¬((15 : Nat) = 6) by omega,
        show ¬((15 : Nat) = 7) by omega, show ¬((15 : Nat) = 8) by omega,
        show ¬((15 : Nat) = 9) by omega, show ¬((15 : Nat) = 10) by omega,
        show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega,
        show ¬((15 : Nat) = 13) by omega, show ¬((15 : Nat) = 14) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        ?_, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨hpc, h2, h3, h4, h5, h6, hm, ?_, True.intro⟩))))))))))))⟩, ?_, ?_, ?_, ?_,
        ?_⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inr rfl))) 0 _ false
      · intro c hc2
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc2]
        exact hendedOther c hc2
      · show upd u.ref.ended 0 true 0 = true
        exact updAtSelf u.ref.ended 0 true
      · intro r vv d cell w rd heq
        simp only [Option.some.injEq, CEv.act.injEq] at heq
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, rfl, hend, Or.inl rfl, Or.inr ⟨hpc, hpc⟩⟩
      · intro m heq; cases heq
      · intro l heq; cases heq
      · intro c pc n cell w sc ds heq; cases heq
      · intro cell w heq; cases heq
    · rw [hend] at hended
      cases hended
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

/-- The acting choice at an invariant, not ended state of `p_priv` is a step
    of machine A and keeps the invariant. -/
theorem priv_actChoice_step {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u) (hend : u.ref.ended 0 = false) :
    CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
        (actChoice (elaborateText p_priv) hw u 0).1
        (actChoice (elaborateText p_priv) hw u 0).2 ∧
      InvPriv (actChoice (elaborateText p_priv) hw u 0).2 := by
  have hu' : InvPriv u := hu
  obtain ⟨hcore, -, -, -, -, hphase⟩ := hu
  have hfin : ¬ CodeFinal (Decl.ofText p_priv) u :=
    not_codeFinal_core (priv_started0 hu') hend (priv_decl_outside 0)
  rcases hphase with ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -, -, -, -, -⟩ | ⟨hpc, -, -, -, -, -, -, hendT, -⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 0) := by
      rw [hpc, priv_instr_elab]
      rfl
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 0) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((4 : Nat) = 3) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 0)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 2 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 2 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
        show ¬((6 : Nat) = 5) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
        show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 3 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
        show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
        show ¬((8 : Nat) = 7) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 3 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.ask 2) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
        show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
        show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_ask hw u.ref 0 _ _ _ 2)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.take 1 2) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
        show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
        show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
        show ¬((10 : Nat) = 9) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_take hw u.ref _ _ _ 1 2)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.msgPayload 4 1) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
        show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
        show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
        show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_msgPayload hw u.ref _ _ _ 4 1)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.arith .lor 5 2 4) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
        show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
        show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
        show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
        show ¬((12 : Nat) = 11) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .lor 5 2 4)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some (.arith .land 6 3 5) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
        show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
        show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
        show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
        show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_arith hw u.ref 0 _ _ _ .land 6 3 5)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc =
        some (.send 0 6 0 0 false none) := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((14 : Nat) = 3) by omega, show ¬((14 : Nat) = 4) by omega,
        show ¬((14 : Nat) = 5) by omega, show ¬((14 : Nat) = 6) by omega,
        show ¬((14 : Nat) = 7) by omega, show ¬((14 : Nat) = 8) by omega,
        show ¬((14 : Nat) = 9) by omega, show ¬((14 : Nat) = 10) by omega,
        show ¬((14 : Nat) = 11) by omega, show ¬((14 : Nat) = 12) by omega,
        show ¬((14 : Nat) = 13) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_send hw u.ref 0 _ _ _ 0 6 0 0 false none)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · have hi : (elaborateText p_priv).instr (u.ctl 0).pc = some .stop := by
      rw [hpc, priv_instr_elab]
      simp only [show ¬((15 : Nat) = 3) by omega, show ¬((15 : Nat) = 4) by omega,
        show ¬((15 : Nat) = 5) by omega, show ¬((15 : Nat) = 6) by omega,
        show ¬((15 : Nat) = 7) by omega, show ¬((15 : Nat) = 8) by omega,
        show ¬((15 : Nat) = 9) by omega, show ¬((15 : Nat) = 10) by omega,
        show ¬((15 : Nat) = 11) by omega, show ¬((15 : Nat) = 12) by omega,
        show ¬((15 : Nat) = 13) by omega, show ¬((15 : Nat) = 14) by omega, ↓reduceIte]
    have hs := actChoice_cstep' hfin (priv_decl_outside 0) (priv_started0 hu') hend hi
      (execOf_stop hw u.ref _ _ _)
    exact ⟨hs, (priv_class hf hc hu' hs).1⟩
  · rw [hendT] at hend
    cases hend

end Gabbro.Core.Goal.M1
