module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_priv` for the middle
  addresses `15` to `22`: the third message payload, the two `land`s
  and the `lor`, and the first three clearing `const`s.
-/

/-- Acting-step classification at `p_priv` in the mid range. -/
theorem priv_act_class_mid {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u)
    (hpcr : (u.ctl 0).pc = pPrivD.length + 11 ∨ (u.ctl 0).pc = pPrivD.length + 12 ∨ (u.ctl 0).pc = pPrivD.length + 13 ∨
      (u.ctl 0).pc = pPrivD.length + 14 ∨ (u.ctl 0).pc = pPrivD.length + 15 ∨ (u.ctl 0).pc = pPrivD.length + 16
      ∨ (u.ctl 0).pc = pPrivD.length + 17 ∨
      (u.ctl 0).pc = pPrivD.length + 18)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hs : CStep (elaborateText p_priv) (Decl.ofText p_priv) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    InvPriv v ∧
    newestReceived v.ref 0 0 = newestReceived u.ref 0 0 ∧
    newestReceived v.ref 0 1 = newestReceived u.ref 0 1 ∧
    newestReceived v.ref 0 2 = newestReceived u.ref 0 2 ∧
    u.ref.ended 0 = false ∧
    ((v.ctl 0).msg 1 = (u.ctl 0).msg 1 ∨ (u.ctl 0).pc = pPrivD.length + 4 ∨ (u.ctl 0).pc = pPrivD.length + 7 ∨
      (u.ctl 0).pc = pPrivD.length + 10) ∧
    ((v.ctl 0).pc = (u.ctl 0).pc + 1 ∨ ((u.ctl 0).pc = pPrivD.length + 25 ∧ (v.ctl 0).pc = pPrivD.length + 25)) := by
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
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · -- message payload at `15` to `16`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬(pPrivD.length + 11 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 11 = pPrivD.length + 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 12 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 12 = pPrivD.length + 11) by omega, ↓reduceIte,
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
      simp only [show ¬(pPrivD.length + 13 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 13 = pPrivD.length + 12) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 14 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 14 = pPrivD.length + 13) by omega, ↓reduceIte,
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
      simp only [show ¬(pPrivD.length + 15 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 15 = pPrivD.length + 14) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 16 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 16 = pPrivD.length + 15) by omega, ↓reduceIte,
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
      simp only [show ¬(pPrivD.length + 17 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 17 = pPrivD.length + 16) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 18 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 18 = pPrivD.length + 17) by omega, ↓reduceIte,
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
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

end Gabbro.Core.Goal.M1
