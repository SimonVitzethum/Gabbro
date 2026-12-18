module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_priv` for the early
  addresses `4` to `14`: the three `const`s setting the question
  registers, and the first two ask/take/message-payload segments plus
  the third ask and take. An acting step keeps the invariant, the
  newest answers, and (except at the takes) the message register, and
  moves to the next address.
-/

/-- Acting-step classification at `p_priv` in the early range. -/
theorem priv_act_class_early {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u)
    (hpcr : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨ (u.ctl 0).pc = 12 ∨
      (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 16 ∨
      (u.ctl 0).pc = 17 ∨ (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvPriv v ∧
    newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
    newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
    newestReceived v.ref 0 2 = newestReceived u.ref 0 2 ∧
    u.ref.ended 0 = false ∧
    ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 17 ∨
      (u.ctl 0).pc = 20) ∧
    ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 35 ∧ (v.ctl 0).pc = 35)) := by
  have hu' := hu
  obtain ⟨hcore, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩
    · -- const `7` at `4` to `5`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, ?_, h8, h9, hm, hend, True.intro⟩)⟩,
        rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 7)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 7)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 (0 % 2 ^ 64) 7 = 0
        rw [updAtSelf]
    · -- const `8` at `5` to `6`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((11 : Nat) = 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, ?_, h9, hm, hend,
          True.intro⟩))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (1 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (1 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 8)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (1 % 2 ^ 64) 8 = 1
        rw [updAtSelf]
    · -- const `9` at `6` to `7`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((12 : Nat) = 10) by omega, show ¬((12 : Nat) = 11) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, h8, ?_, hm, hend,
          True.intro⟩)))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (2 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 9)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (2 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 9)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (2 % 2 ^ 64) 9 = 2
        rw [updAtSelf]
    · -- ask at `7` to `8`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((13 : Nat) = 10) by omega, show ¬((13 : Nat) = 11) by omega,
        show ¬((13 : Nat) = 12) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, hm,
          hend, True.intro⟩))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
    · -- take at `8` to `9`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((14 : Nat) = 10) by omega, show ¬((14 : Nat) = 11) by omega,
        show ¬((14 : Nat) = 12) by omega, show ¬((14 : Nat) = 13) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg7A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 7 = 0 := h7
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9,
          ?_, hend, True.intro⟩)))))⟩, rfl, rfl, rfl, hend, Or.inr (Or.inl hpc),
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 7)) 1 =
            none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 7)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0
        rw [updAtSelf, hreg7A]
        cases hnew : newestReceived u.ref 0 0 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
    · -- message payload at `9` to `10`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega,
        show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
        show ¬((15 : Nat) = 14) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h4, h5, h6, h7,
          h8, h9, hm, hend, True.intro⟩))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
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
    · -- ask at `10` to `11`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
        show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
        show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h3, h4, h5,
          h6, h7, h8, h9, hm, hend, True.intro⟩)))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · refine Or.inl ?_
          show (u.ctl 0).reg 2 = 0
          rw [h2, hnone]
          rfl
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 2 = m'.payload % 2 ^ 64
          rw [h2, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
    · -- take at `11` to `12`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega,
        show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
        show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
        show ¬((17 : Nat) = 16) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg8A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 = 1 := h8
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3,
          h4, h5, h6, h7, h8, h9, ?_, hend, True.intro⟩))))))))⟩, rfl, rfl, rfl, hend,
        Or.inr (Or.inr (Or.inl hpc)), Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8)) 1 =
            none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 1
        rw [updAtSelf, hreg8A]
        cases hnew : newestReceived u.ref 0 1 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
    · -- message payload at `12` to `13`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega,
        show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
        show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,
          h2, ?_, h4, h5, h6, h7, h8, h9, hm, hend, True.intro⟩)))))))))⟩, rfl, rfl, rfl,
        hend, Or.inl rfl, Or.inl rfl⟩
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
    · -- ask at `13` to `14`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega,
        show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
        show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega,
        show ¬((19 : Nat) = 18) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨?_, h2, ?_, h4, h5, h6, h7, h8, h9, hm, hend, True.intro⟩))))))))))⟩, rfl, rfl,
        rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · refine Or.inl ?_
          show (u.ctl 0).reg 3 = 0
          rw [h3, hnone]
          rfl
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 3 = m'.payload % 2 ^ 64
          rw [h3, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
    · -- take at `14` to `15`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega,
        show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
        show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega,
        show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      have hreg9A : ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 = 2 := h9
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, ?_, hend, True.intro⟩)))))))))))⟩,
        rfl, rfl, rfl, hend, Or.inr (Or.inr (Or.inr hpc)), Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ true
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 9)) 1 =
            none ∨
          ∃ m, upd ((u.ctl 0).atJoin (elaborateText p_priv)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_priv)).reg 9)) 1 =
            some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 2
        rw [updAtSelf, hreg9A]
        cases hnew : newestReceived u.ref 0 2 with
        | none => exact Or.inl rfl
        | some m =>
          exact Or.inr ⟨m, rfl, (newestReceived_some_mem hnew).1,
            (newestReceived_some_mem hnew).2⟩
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

end Gabbro.Core.Goal.M1
