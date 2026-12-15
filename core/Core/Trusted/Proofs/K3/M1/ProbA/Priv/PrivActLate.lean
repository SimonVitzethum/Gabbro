module

public import Core.Trusted.Proofs.K3.M1.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_priv` for the late
  addresses: an acting step keeps the invariant, the newest answers, and
  (except at the takes) the message register, and moves to the next
  address except at the stop.
-/

/-- Acting-step classification at `p_priv` in the late range. -/
theorem priv_act_class_late {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u)
    (hpcr : (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 11 ∨ (u.ctl 0).pc = 12 ∨
      (u.ctl 0).pc = 13 ∨ (u.ctl 0).pc = 14 ∨ (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 15)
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
          h6, hm, hend, True.intro⟩)))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inl ⟨_, rfl⟩)) 0 _ false
      · exact congrArg (· + 1) hpc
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
          h4, h5, h6, ?_, hend, True.intro⟩))))))))⟩, rfl, rfl, rfl, hend, Or.inr (Or.inr (Or.inr hpc)), Or.inl rfl⟩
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
          h3, ?_, h5, h6, hm, hend, True.intro⟩)))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
          ⟨?_, h2, h3, h4, ?_, h6, hm, hend, True.intro⟩))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
          (Or.inl ⟨?_, h2, h3, h4, h5, ?_, hm, hend, True.intro⟩)))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
          (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, hm, hend, True.intro⟩))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false
      · exact congrArg (· + 1) hpc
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
          (Or.inr (Or.inr ⟨hpc, h2, h3, h4, h5, h6, hm, ?_, True.intro⟩))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inr ⟨hpc, hpc⟩⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inr rfl))) 0 _ false
      · intro c hc2
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc2]
        exact hendedOther c hc2
      · show upd u.ref.ended 0 true 0 = true
        exact updAtSelf u.ref.ended 0 true
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

    · rw [hend] at hended
      cases hended

end Gabbro.Core.Goal.M1
