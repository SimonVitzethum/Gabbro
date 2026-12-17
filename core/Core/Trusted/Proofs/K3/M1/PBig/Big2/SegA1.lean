module
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp3
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Act classification of the first segment of `p_big` (assignment K3-W3), part one: the
  constant at `3` and the taken branch at `4` of the branch segment.
-/
/-- Act classification at program counter `3` of `p_big`: the constant. -/
theorem act_branch3 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[0]? = some (.const (.num 5) 1) := by
    rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
    rfl
  have hi : (elaborateText p_big).instr (pBigBase) = some (.const 5 1) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab).next).pc = (u.ctl 0).pc + 1 := rfl
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl ?_ ?_ ?_
  · exact ctlLab_mem_of_mem
      (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab).next).pc
    omega
  · unfold PBigPhase
    repeat' apply And.intro
    · exact hu.ended.1
    · exact fun _ => hu.ended.2.1 (by omega)
    · exact fun h => absurd (hu.ended.2.2 h) (by omega)
    · show pBigBase ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc
      omega
    · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 147
      omega
    · intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next) c').pc = pBigBase
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 141 then 0 else if ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 142 then
        1 else 0) else 0
      exact dom_convert hu.dom (by omega) (by omega)
    · intro h
      show ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.reg 0 = 0
      change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 5 (1 % 2 ^ 64) 0 = 0
      rw [updAtOther _ _ (show (0 : Nat) ≠ 5 by omega)]
      exact hu.reg0.1 (by omega)
    · intro h
      have h2 : ((pBigBase + 5 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 27)
          ∨ (pBigBase + 30 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
          5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 141)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 142 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 34 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 37 ∨
        pBigBase + 43 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 46 ∨
        pBigBase + 57 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 59 ∨
        pBigBase + 65 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 68 ∨
        pBigBase + 74 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 77 ∨
        pBigBase + 83 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 85 ∨
        pBigBase + 91 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 93 ∨
        pBigBase + 115 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 120 ∨
        pBigBase + 132 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 133) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 35 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 36 ∨
        pBigBase + 44 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 45 ∨ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc = pBigBase + 58 ∨
        pBigBase + 66 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 67 ∨
        pBigBase + 75 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 76 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 84 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 92 ∨
        pBigBase + 116 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 118) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 95 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 98 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 99 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 101 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 104 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 105) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 1 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 140) := h
      rcases h2 with h | h
      · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.reg 5 = 1
        change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 5 (1 % 2 ^ 64) 5 = 1
        rw [updAtSelf]
      · omega
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc = pBigBase + 26 ∨
        pBigBase + 33 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 37 ∨
        pBigBase + 42 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 46 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 51 ∨
        pBigBase + 56 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 59 ∨
        pBigBase + 64 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 68 ∨
        pBigBase + 73 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 77 ∨
        pBigBase + 82 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 85 ∨
        pBigBase + 90 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 93 ∨
        pBigBase + 98 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 99 ∨
        pBigBase + 104 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 106 ∨
        pBigBase + 111 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 119) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 16) ∨ (pBigBase + 131 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 133) :=
        h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 114 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 120) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 17) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 14 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 18) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 16) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 14 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 16) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 14 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 17) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 114 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 119) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((pBigBase + 117 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5
          1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 118)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 11 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 14) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 138 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.askedCount (by omega)
    · intro h
      have h2 : (pBigBase + 119 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 122) := h
      exact absurd h2 (by omega)
    · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
        x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 15 ∨ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
              p_big))).ctlLab).next.pc = pBigBase + 16))
      exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 15 ∨ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
              p_big))).ctlLab).next.pc = pBigBase + 16 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 133))
      exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 133)
      exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ≤ pBigBase + 134) := h
      exact hu.ticketLocks.1 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ≤ pBigBase + 134) := h
      exact hu.ticketLocks.2.1 (by omega)
    · intro h
      have h2 : ((((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc = pBigBase + 135 ∨ (((((u.ctl 0).atJoin (elaborateText
          p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 135))) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 136 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 136) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.ticketLocks.2.2.2.2.2 (by omega)

end Gabbro.Core.Goal.M1
