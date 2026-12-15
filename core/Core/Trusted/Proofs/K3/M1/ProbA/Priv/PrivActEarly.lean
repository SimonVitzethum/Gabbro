module

public import Core.Trusted.Proofs.K3.M1.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_priv` for the early
  addresses: an acting step keeps the invariant, the newest answers, and
  (except at the takes) the message register, and moves to the next
  address except at the stop.
-/

/-- Acting-step classification at `p_priv` in the early range. -/
theorem priv_act_class_early {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u)
    (hpcr : (u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨
      (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvPriv v ∧
    newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
    newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
    newestReceived v.ref 0 2 = newestReceived u.ref 0 2 ∧
    u.ref.ended 0 = false ∧
    ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 7 ∨
      (u.ctl 0).pc = 10) ∧
    ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 15 ∧ (v.ctl 0).pc = 15)) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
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
        Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, hm, hend, True.intro⟩)⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
    · -- take at `4` to `5`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((4 : Nat) = 3) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg0A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 = 0 := hreg0
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, ?_, hend, True.intro⟩))⟩, rfl, rfl, rfl, hend, Or.inr (Or.inl hpc), Or.inl rfl⟩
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
    · -- message payload at `5` to `6`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h4, h5, h6, hm, hend, True.intro⟩)))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
          True.intro⟩))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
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
          True.intro⟩)))))⟩, rfl, rfl, rfl, hend, Or.inr (Or.inr (Or.inl hpc)), Or.inl rfl⟩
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
          hend, True.intro⟩))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 <;> omega

end Gabbro.Core.Goal.M1
