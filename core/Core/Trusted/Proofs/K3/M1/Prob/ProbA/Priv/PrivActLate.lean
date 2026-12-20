module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step classification at `p_priv` for the late
  addresses `23` to `29`: the remaining clearing `const`s, the send
  and the stop.
-/

/-- Acting-step classification at `p_priv` in the late range. -/
theorem priv_act_class_late {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {u : CSys} (hu : InvPriv u)
    (hpcr : (u.ctl 0).pc = pPrivD.length + 19 ∨ (u.ctl 0).pc = pPrivD.length + 20 ∨ (u.ctl 0).pc = pPrivD.length + 21 ∨
      (u.ctl 0).pc = pPrivD.length + 22 ∨ (u.ctl 0).pc = pPrivD.length + 23 ∨ (u.ctl 0).pc = pPrivD.length + 24
      ∨ (u.ctl 0).pc = pPrivD.length + 25 ∨
      (u.ctl 0).pc = pPrivD.length + 25)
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
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · rcases hpcr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    · -- const `3` at `23` to `24`
      rw [hpc, priv_instr_elab] at hinstr
      simp only [show ¬(pPrivD.length + 19 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 19 = pPrivD.length + 18) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 20 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 20 = pPrivD.length + 19) by omega, ↓reduceIte,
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
      simp only [show ¬(pPrivD.length + 21 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 21 = pPrivD.length + 20) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 22 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 22 = pPrivD.length + 21) by omega, ↓reduceIte,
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
      simp only [show ¬(pPrivD.length + 23 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 21) by omega,
        show ¬(pPrivD.length + 23 = pPrivD.length + 22) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pPrivD.length + 24 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 21) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 22) by omega,
        show ¬(pPrivD.length + 24 = pPrivD.length + 23) by omega, ↓reduceIte,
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
      simp only [show ¬(pPrivD.length + 25 = pPrivD.length) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 1) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 2) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 3) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 4) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 5) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 6) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 7) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 8) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 9) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 10) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 11) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 12) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 13) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 14) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 15) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 16) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 17) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 18) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 19) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 20) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 21) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 22) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 23) by omega,
        show ¬(pPrivD.length + 25 = pPrivD.length + 24) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
