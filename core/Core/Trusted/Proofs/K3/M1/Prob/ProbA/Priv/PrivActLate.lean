module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_priv` for the late
  addresses `15` to `29`: the third message payload, the two `land`s
  and the `lor` computing the send payload, the clearing `const`s
  before the send, the send and the stop. An acting step keeps the
  invariant, the newest answers, and the message register, and moves
  to the next address except at the stop.
-/

/-- Acting-step classification at `p_priv` in the late range. -/
theorem priv_act_class_late {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u)
    (hpcr : (u.ctl 0).pc = 15 ∨ (u.ctl 0).pc = 16 ∨ (u.ctl 0).pc = 17 ∨
      (u.ctl 0).pc = 18 ∨ (u.ctl 0).pc = 19 ∨ (u.ctl 0).pc = 20 ∨ (u.ctl 0).pc = 21 ∨
      (u.ctl 0).pc = 22 ∨ (u.ctl 0).pc = 23 ∨ (u.ctl 0).pc = 24 ∨ (u.ctl 0).pc = 25 ∨
      (u.ctl 0).pc = 26 ∨ (u.ctl 0).pc = 27 ∨ (u.ctl 0).pc = 28 ∨ (u.ctl 0).pc = 29 ∨
      (u.ctl 0).pc = 29)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvPriv v ∧
    newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
    newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
    newestReceived v.ref 0 2 = newestReceived u.ref 0 2 ∧
    u.ref.ended 0 = false ∧
    ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 11 ∨
      (u.ctl 0).pc = 14) ∧
    ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = 29 ∧ (v.ctl 0).pc = 29)) := by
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
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
        h1 | h1 | h1 <;> omega
    · -- message payload at `15` to `16`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((15 : Nat) = 4) by omega, show ¬((15 : Nat) = 5) by omega,
        show ¬((15 : Nat) = 6) by omega, show ¬((15 : Nat) = 7) by omega,
        show ¬((15 : Nat) = 8) by omega, show ¬((15 : Nat) = 9) by omega,
        show ¬((15 : Nat) = 10) by omega, show ¬((15 : Nat) = 11) by omega,
        show ¬((15 : Nat) = 12) by omega, show ¬((15 : Nat) = 13) by omega,
        show ¬((15 : Nat) = 14) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, ?_, h5, h6, h7, h8, h9, hm, hend,
            True.intro⟩))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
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
    · -- land at `16` to `17`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((16 : Nat) = 4) by omega, show ¬((16 : Nat) = 5) by omega,
        show ¬((16 : Nat) = 6) by omega, show ¬((16 : Nat) = 7) by omega,
        show ¬((16 : Nat) = 8) by omega, show ¬((16 : Nat) = 9) by omega,
        show ¬((16 : Nat) = 10) by omega, show ¬((16 : Nat) = 11) by omega,
        show ¬((16 : Nat) = 12) by omega, show ¬((16 : Nat) = 13) by omega,
        show ¬((16 : Nat) = 14) by omega, show ¬((16 : Nat) = 15) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, ?_, ?_, h6, h7, h8, h9, hm, hend,
            True.intro⟩)))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8)) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 2)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 8)) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 5)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · rcases hm with hnone | ⟨m', hm', hmem, hqid⟩
        · refine Or.inl ?_
          show (u.ctl 0).reg 4 = 0
          rw [h4, hnone]
          rfl
        · refine Or.inr ⟨m', hmem, hqid, ?_⟩
          show (u.ctl 0).reg 4 = m'.payload % 2 ^ 64
          rw [h4, hm']
          simp only [Option.elim_some]
          rw [Nat.mod_eq_of_lt (priv_refCore_payload_lt hcore hmem)]
      · rfl
    · -- lor at `17` to `18`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((17 : Nat) = 4) by omega, show ¬((17 : Nat) = 5) by omega,
        show ¬((17 : Nat) = 6) by omega, show ¬((17 : Nat) = 7) by omega,
        show ¬((17 : Nat) = 8) by omega, show ¬((17 : Nat) = 9) by omega,
        show ¬((17 : Nat) = 10) by omega, show ¬((17 : Nat) = 11) by omega,
        show ¬((17 : Nat) = 12) by omega, show ¬((17 : Nat) = 13) by omega,
        show ¬((17 : Nat) = 14) by omega, show ¬((17 : Nat) = 15) by omega,
        show ¬((17 : Nat) = 16) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, ?_, h6, h7, h8, h9, hm, hend,
            True.intro⟩))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.lor (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4)) % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.lor (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4)) % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 5)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5
            ((Nat.lor (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)
              (((u.ctl 0).atJoin (elaborateText p_priv)).reg 4)) % 2 ^ 64) 5 =
          (Nat.lor ((Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64)
            ((u.ctl 0).reg 4)) % 2 ^ 64
        rw [updAtSelf]
        show (Nat.lor ((u.ctl 0).reg 5) ((u.ctl 0).reg 4)) % 2 ^ 64 =
          (Nat.lor ((Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64)
            ((u.ctl 0).reg 4)) % 2 ^ 64
        rw [h5]
    · -- land at `18` to `19`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((18 : Nat) = 4) by omega, show ¬((18 : Nat) = 5) by omega,
        show ¬((18 : Nat) = 6) by omega, show ¬((18 : Nat) = 7) by omega,
        show ¬((18 : Nat) = 8) by omega, show ¬((18 : Nat) = 9) by omega,
        show ¬((18 : Nat) = 10) by omega, show ¬((18 : Nat) = 11) by omega,
        show ¬((18 : Nat) = 12) by omega, show ¬((18 : Nat) = 13) by omega,
        show ¬((18 : Nat) = 14) by omega, show ¬((18 : Nat) = 15) by omega,
        show ¬((18 : Nat) = 16) by omega, show ¬((18 : Nat) = 17) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, ?_, h7, h8, h9, hm,
            hend, True.intro⟩)))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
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
      · -- the frozen combination from the three frozen registers
        rcases h2 with h2z | ⟨m0, hm0, hq0, hr0⟩
        · rcases h3 with h3z | ⟨m1, hm1, hq1, hr1⟩
          · rcases h4 with h4z | ⟨m2, hm2, hq2, hr2⟩
            · refine ⟨0, 0, 0, ?_, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo 0 0 0
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo 0 0 0
              rw [h5, h8, h2z, h3z, h4z]
              rfl
            · refine ⟨0, 0, m2.payload, ?_, Or.inl rfl, Or.inl rfl,
                Or.inr ⟨m2, hm2, hq2, rfl⟩⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo 0 0 m2.payload
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo 0 0 m2.payload
              rw [h5, h8, h2z, h3z, hr2]
              rfl
          · rcases h4 with h4z | ⟨m2, hm2, hq2, hr2⟩
            · refine ⟨0, m1.payload, 0, ?_, Or.inl rfl,
                Or.inr ⟨m1, hm1, hq1, rfl⟩, Or.inl rfl⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo 0 m1.payload 0
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo 0 m1.payload 0
              rw [h5, h8, h2z, hr1, h4z]
              rfl
            · refine ⟨0, m1.payload, m2.payload, ?_, Or.inl rfl,
                Or.inr ⟨m1, hm1, hq1, rfl⟩, Or.inr ⟨m2, hm2, hq2, rfl⟩⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo 0 m1.payload m2.payload
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo 0 m1.payload m2.payload
              rw [h5, h8, h2z, hr1, hr2]
              rfl
        · rcases h3 with h3z | ⟨m1, hm1, hq1, hr1⟩
          · rcases h4 with h4z | ⟨m2, hm2, hq2, hr2⟩
            · refine ⟨m0.payload, 0, 0, ?_, Or.inr ⟨m0, hm0, hq0, rfl⟩, Or.inl rfl,
                Or.inl rfl⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo m0.payload 0 0
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo m0.payload 0 0
              rw [h5, h8, hr0, h3z, h4z]
              rfl
            · refine ⟨m0.payload, 0, m2.payload, ?_, Or.inr ⟨m0, hm0, hq0, rfl⟩,
                Or.inl rfl, Or.inr ⟨m2, hm2, hq2, rfl⟩⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo m0.payload 0 m2.payload
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo m0.payload 0 m2.payload
              rw [h5, h8, hr0, h3z, hr2]
              rfl
          · rcases h4 with h4z | ⟨m2, hm2, hq2, hr2⟩
            · refine ⟨m0.payload, m1.payload, 0, ?_, Or.inr ⟨m0, hm0, hq0, rfl⟩,
                Or.inr ⟨m1, hm1, hq1, rfl⟩, Or.inl rfl⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo m0.payload m1.payload 0
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo m0.payload m1.payload 0
              rw [h5, h8, hr0, hr1, h4z]
              rfl
            · refine ⟨m0.payload, m1.payload, m2.payload, ?_,
                Or.inr ⟨m0, hm0, hq0, rfl⟩, Or.inr ⟨m1, hm1, hq1, rfl⟩,
                Or.inr ⟨m2, hm2, hq2, rfl⟩⟩
              show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 6
                  ((Nat.land (((u.ctl 0).atJoin (elaborateText p_priv)).reg 3)
                    (((u.ctl 0).atJoin (elaborateText p_priv)).reg 5)) % 2 ^ 64) 6 =
                PrivCombo m0.payload m1.payload m2.payload
              rw [updAtSelf]
              show (Nat.land ((u.ctl 0).reg 3) ((u.ctl 0).reg 5)) % 2 ^ 64 =
                PrivCombo m0.payload m1.payload m2.payload
              rw [h5, h8, hr0, hr1, hr2]
              rfl
    · -- const `0` at `19` to `20`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((19 : Nat) = 4) by omega, show ¬((19 : Nat) = 5) by omega,
        show ¬((19 : Nat) = 6) by omega, show ¬((19 : Nat) = 7) by omega,
        show ¬((19 : Nat) = 8) by omega, show ¬((19 : Nat) = 9) by omega,
        show ¬((19 : Nat) = 10) by omega, show ¬((19 : Nat) = 11) by omega,
        show ¬((19 : Nat) = 12) by omega, show ¬((19 : Nat) = 13) by omega,
        show ¬((19 : Nat) = 14) by omega, show ¬((19 : Nat) = 15) by omega,
        show ¬((19 : Nat) = 16) by omega, show ¬((19 : Nat) = 17) by omega,
        show ¬((19 : Nat) = 18) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6,
            h7, h8, h9, hm, hend, True.intro⟩))))))))))))))))⟩, rfl, rfl, rfl, hend,
        Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 0 (0 % 2 ^ 64) 0 = 0
        rw [updAtSelf]
      · exact congrArg (· + 1) hpc
    · -- const `1` at `20` to `21`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((20 : Nat) = 4) by omega, show ¬((20 : Nat) = 5) by omega,
        show ¬((20 : Nat) = 6) by omega, show ¬((20 : Nat) = 7) by omega,
        show ¬((20 : Nat) = 8) by omega, show ¬((20 : Nat) = 9) by omega,
        show ¬((20 : Nat) = 10) by omega, show ¬((20 : Nat) = 11) by omega,
        show ¬((20 : Nat) = 12) by omega, show ¬((20 : Nat) = 13) by omega,
        show ¬((20 : Nat) = 14) by omega, show ¬((20 : Nat) = 15) by omega,
        show ¬((20 : Nat) = 16) by omega, show ¬((20 : Nat) = 17) by omega,
        show ¬((20 : Nat) = 18) by omega, show ¬((20 : Nat) = 19) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6,
            h7, h8, h9, hm, hend, True.intro⟩)))))))))))))))))⟩, rfl, rfl, rfl, hend,
        Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 1 (0 % 2 ^ 64) 1 = 0
        rw [updAtSelf]
      · exact congrArg (· + 1) hpc
    · -- const `5` at `21` to `22`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((21 : Nat) = 4) by omega, show ¬((21 : Nat) = 5) by omega,
        show ¬((21 : Nat) = 6) by omega, show ¬((21 : Nat) = 7) by omega,
        show ¬((21 : Nat) = 8) by omega, show ¬((21 : Nat) = 9) by omega,
        show ¬((21 : Nat) = 10) by omega, show ¬((21 : Nat) = 11) by omega,
        show ¬((21 : Nat) = 12) by omega, show ¬((21 : Nat) = 13) by omega,
        show ¬((21 : Nat) = 14) by omega, show ¬((21 : Nat) = 15) by omega,
        show ¬((21 : Nat) = 16) by omega, show ¬((21 : Nat) = 17) by omega,
        show ¬((21 : Nat) = 18) by omega, show ¬((21 : Nat) = 19) by omega,
        show ¬((21 : Nat) = 20) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4,
            ?_, h6, h7, h8, h9, hm, hend, True.intro⟩))))))))))))))))))⟩, rfl, rfl, rfl,
        hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 5)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 5)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 5 (0 % 2 ^ 64) 5 = 0
        rw [updAtSelf]
    · -- const `2` at `22` to `23`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((22 : Nat) = 4) by omega, show ¬((22 : Nat) = 5) by omega,
        show ¬((22 : Nat) = 6) by omega, show ¬((22 : Nat) = 7) by omega,
        show ¬((22 : Nat) = 8) by omega, show ¬((22 : Nat) = 9) by omega,
        show ¬((22 : Nat) = 10) by omega, show ¬((22 : Nat) = 11) by omega,
        show ¬((22 : Nat) = 12) by omega, show ¬((22 : Nat) = 13) by omega,
        show ¬((22 : Nat) = 14) by omega, show ¬((22 : Nat) = 15) by omega,
        show ¬((22 : Nat) = 16) by omega, show ¬((22 : Nat) = 17) by omega,
        show ¬((22 : Nat) = 18) by omega, show ¬((22 : Nat) = 19) by omega,
        show ¬((22 : Nat) = 20) by omega, show ¬((22 : Nat) = 21) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_,
            h3, h4, h5, h6, h7, h8, h9, hm, hend, True.intro⟩)))))))))))))))))))⟩, rfl,
        rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 2)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 2 (0 % 2 ^ 64) 2 = 0
        rw [updAtSelf]
    · -- const `3` at `23` to `24`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((23 : Nat) = 4) by omega, show ¬((23 : Nat) = 5) by omega,
        show ¬((23 : Nat) = 6) by omega, show ¬((23 : Nat) = 7) by omega,
        show ¬((23 : Nat) = 8) by omega, show ¬((23 : Nat) = 9) by omega,
        show ¬((23 : Nat) = 10) by omega, show ¬((23 : Nat) = 11) by omega,
        show ¬((23 : Nat) = 12) by omega, show ¬((23 : Nat) = 13) by omega,
        show ¬((23 : Nat) = 14) by omega, show ¬((23 : Nat) = 15) by omega,
        show ¬((23 : Nat) = 16) by omega, show ¬((23 : Nat) = 17) by omega,
        show ¬((23 : Nat) = 18) by omega, show ¬((23 : Nat) = 19) by omega,
        show ¬((23 : Nat) = 20) by omega, show ¬((23 : Nat) = 21) by omega,
        show ¬((23 : Nat) = 22) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨?_, h2, ?_, h4, h5, h6, h7, h8, h9, hm, hend, True.intro⟩))))))))))))))))))))⟩,
        rfl, rfl, rfl, hend, Or.inl rfl, Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 3)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 3 (0 % 2 ^ 64) 3 = 0
        rw [updAtSelf]
    · -- const `4` at `24` to `25`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((24 : Nat) = 4) by omega, show ¬((24 : Nat) = 5) by omega,
        show ¬((24 : Nat) = 6) by omega, show ¬((24 : Nat) = 7) by omega,
        show ¬((24 : Nat) = 8) by omega, show ¬((24 : Nat) = 9) by omega,
        show ¬((24 : Nat) = 10) by omega, show ¬((24 : Nat) = 11) by omega,
        show ¬((24 : Nat) = 12) by omega, show ¬((24 : Nat) = 13) by omega,
        show ¬((24 : Nat) = 14) by omega, show ¬((24 : Nat) = 15) by omega,
        show ¬((24 : Nat) = 16) by omega, show ¬((24 : Nat) = 17) by omega,
        show ¬((24 : Nat) = 18) by omega, show ¬((24 : Nat) = 19) by omega,
        show ¬((24 : Nat) = 20) by omega, show ¬((24 : Nat) = 21) by omega,
        show ¬((24 : Nat) = 22) by omega, show ¬((24 : Nat) = 23) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨?_, h2, h3, ?_, h5, h6, h7, h8, h9, hm, hend,
            True.intro⟩)))))))))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 4)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 4)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin ( elaborateText p_priv)).reg 4 (0 % 2 ^ 64) 4 = 0
        rw [updAtSelf]
    · -- const `7` at `25` to `26`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((25 : Nat) = 4) by omega, show ¬((25 : Nat) = 5) by omega,
        show ¬((25 : Nat) = 6) by omega, show ¬((25 : Nat) = 7) by omega,
        show ¬((25 : Nat) = 8) by omega, show ¬((25 : Nat) = 9) by omega,
        show ¬((25 : Nat) = 10) by omega, show ¬((25 : Nat) = 11) by omega,
        show ¬((25 : Nat) = 12) by omega, show ¬((25 : Nat) = 13) by omega,
        show ¬((25 : Nat) = 14) by omega, show ¬((25 : Nat) = 15) by omega,
        show ¬((25 : Nat) = 16) by omega, show ¬((25 : Nat) = 17) by omega,
        show ¬((25 : Nat) = 18) by omega, show ¬((25 : Nat) = 19) by omega,
        show ¬((25 : Nat) = 20) by omega, show ¬((25 : Nat) = 21) by omega,
        show ¬((25 : Nat) = 22) by omega, show ¬((25 : Nat) = 23) by omega,
        show ¬((25 : Nat) = 24) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, ?_, h8, h9, hm, hend,
            True.intro⟩))))))))))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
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
    · -- const `8` at `26` to `27`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((26 : Nat) = 4) by omega, show ¬((26 : Nat) = 5) by omega,
        show ¬((26 : Nat) = 6) by omega, show ¬((26 : Nat) = 7) by omega,
        show ¬((26 : Nat) = 8) by omega, show ¬((26 : Nat) = 9) by omega,
        show ¬((26 : Nat) = 10) by omega, show ¬((26 : Nat) = 11) by omega,
        show ¬((26 : Nat) = 12) by omega, show ¬((26 : Nat) = 13) by omega,
        show ¬((26 : Nat) = 14) by omega, show ¬((26 : Nat) = 15) by omega,
        show ¬((26 : Nat) = 16) by omega, show ¬((26 : Nat) = 17) by omega,
        show ¬((26 : Nat) = 18) by omega, show ¬((26 : Nat) = 19) by omega,
        show ¬((26 : Nat) = 20) by omega, show ¬((26 : Nat) = 21) by omega,
        show ¬((26 : Nat) = 22) by omega, show ¬((26 : Nat) = 23) by omega,
        show ¬((26 : Nat) = 24) by omega, show ¬((26 : Nat) = 25) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, ?_, h9, hm, hend,
            True.intro⟩)))))))))))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 8)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 8 (0 % 2 ^ 64) 8 = 0
        rw [updAtSelf]
    · -- const `9` at `27` to `28`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((27 : Nat) = 4) by omega, show ¬((27 : Nat) = 5) by omega,
        show ¬((27 : Nat) = 6) by omega, show ¬((27 : Nat) = 7) by omega,
        show ¬((27 : Nat) = 8) by omega, show ¬((27 : Nat) = 9) by omega,
        show ¬((27 : Nat) = 10) by omega, show ¬((27 : Nat) = 11) by omega,
        show ¬((27 : Nat) = 12) by omega, show ¬((27 : Nat) = 13) by omega,
        show ¬((27 : Nat) = 14) by omega, show ¬((27 : Nat) = 15) by omega,
        show ¬((27 : Nat) = 16) by omega, show ¬((27 : Nat) = 17) by omega,
        show ¬((27 : Nat) = 18) by omega, show ¬((27 : Nat) = 19) by omega,
        show ¬((27 : Nat) = 20) by omega, show ¬((27 : Nat) = 21) by omega,
        show ¬((27 : Nat) = 22) by omega, show ¬((27 : Nat) = 23) by omega,
        show ¬((27 : Nat) = 24) by omega, show ¬((27 : Nat) = 25) by omega,
        show ¬((27 : Nat) = 26) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, ?_, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, h8, ?_, hm, hend,
            True.intro⟩))))))))))))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inl rfl) 0 _ false
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (0 % 2 ^ 64) 0 = 0
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 9)]
        exact hreg0
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (0 % 2 ^ 64) 1 = 0
        rw [updAtOther _ _ (by omega : (1 : Nat) ≠ 9)]
        exact hreg1
      · exact congrArg (· + 1) hpc
      · show upd ((u.ctl 0).atJoin (elaborateText p_priv)).reg 9 (0 % 2 ^ 64) 9 = 0
        rw [updAtSelf]
    · -- send at `28` to `29`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((28 : Nat) = 4) by omega, show ¬((28 : Nat) = 5) by omega,
        show ¬((28 : Nat) = 6) by omega, show ¬((28 : Nat) = 7) by omega,
        show ¬((28 : Nat) = 8) by omega, show ¬((28 : Nat) = 9) by omega,
        show ¬((28 : Nat) = 10) by omega, show ¬((28 : Nat) = 11) by omega,
        show ¬((28 : Nat) = 12) by omega, show ¬((28 : Nat) = 13) by omega,
        show ¬((28 : Nat) = 14) by omega, show ¬((28 : Nat) = 15) by omega,
        show ¬((28 : Nat) = 16) by omega, show ¬((28 : Nat) = 17) by omega,
        show ¬((28 : Nat) = 18) by omega, show ¬((28 : Nat) = 19) by omega,
        show ¬((28 : Nat) = 20) by omega, show ¬((28 : Nat) = 21) by omega,
        show ¬((28 : Nat) = 22) by omega, show ¬((28 : Nat) = 23) by omega,
        show ¬((28 : Nat) = 24) by omega, show ¬((28 : Nat) = 25) by omega,
        show ¬((28 : Nat) = 26) by omega, show ¬((28 : Nat) = 27) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        fun c hc2 => hendedOther c hc2, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, hm,
            hend, True.intro⟩)))))))))))))))))))))))))⟩, rfl, rfl, rfl, hend, Or.inl rfl,
        Or.inl rfl⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))) 0 _ false
      · exact congrArg (· + 1) hpc
    · -- stop at `29` to ended
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬((29 : Nat) = 4) by omega, show ¬((29 : Nat) = 5) by omega,
        show ¬((29 : Nat) = 6) by omega, show ¬((29 : Nat) = 7) by omega,
        show ¬((29 : Nat) = 8) by omega, show ¬((29 : Nat) = 9) by omega,
        show ¬((29 : Nat) = 10) by omega, show ¬((29 : Nat) = 11) by omega,
        show ¬((29 : Nat) = 12) by omega, show ¬((29 : Nat) = 13) by omega,
        show ¬((29 : Nat) = 14) by omega, show ¬((29 : Nat) = 15) by omega,
        show ¬((29 : Nat) = 16) by omega, show ¬((29 : Nat) = 17) by omega,
        show ¬((29 : Nat) = 18) by omega, show ¬((29 : Nat) = 19) by omega,
        show ¬((29 : Nat) = 20) by omega, show ¬((29 : Nat) = 21) by omega,
        show ¬((29 : Nat) = 22) by omega, show ¬((29 : Nat) = 23) by omega,
        show ¬((29 : Nat) = 24) by omega, show ¬((29 : Nat) = 25) by omega,
        show ¬((29 : Nat) = 26) by omega, show ¬((29 : Nat) = 27) by omega,
        show ¬((29 : Nat) = 28) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨ ⟨?_,
        fun c hc2 => (updAtOther _ _ hc2).trans (hctlOther c hc2),
        ?_, hreg0, hreg1,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, h2, h3, h4, h5, h6, h7, h8,
            h9, hm, ?_, True.intro⟩)))))))))))))))))))))))))⟩, rfl, rfl, rfl, hend,
        Or.inl rfl, Or.inr ⟨hpc, hpc⟩⟩
      · exact refCore_actRef hcore (Or.inr (Or.inr (Or.inr rfl))) 0 _ false
      · intro c hc2
        show upd u.ref.ended 0 true c = false
        rw [updAtOther _ _ hc2]
        exact hendedOther c hc2
      · show upd u.ref.ended 0 true 0 = true
        exact updAtSelf u.ref.ended 0 true
    · rw [hend] at hended
      cases hended

end Gabbro.Core.Goal.M1
