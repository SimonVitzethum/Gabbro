module
public import Core.Trusted.Proofs.K3.M1.Big.SegHelp3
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
  · exact ctlLab_eq_zero_of_all_zero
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
        p_big))).ctlLab).next.pc ≤ pBigBase + 109
      omega
    · intro c' hc'
      change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next) c').pc = pBigBase
      rw [updAtOther _ _ hc']
      exact hu.pcRange.2.2 c' hc'
    · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 103 then 0 else if ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 104 then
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
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 16)
          ∨ (pBigBase + 19 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
          5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 103)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 104 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 21 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 24 ∨ pBigBase + 28 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 31 ∨ pBigBase + 38 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 40 ∨ pBigBase + 44 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 47 ∨ pBigBase + 51 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 54 ∨ pBigBase + 58 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 60 ∨ pBigBase + 64 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 66 ∨ pBigBase + 80 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 85 ∨ pBigBase + 93 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 94) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 22 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 23 ∨ pBigBase + 29 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 30 ∨ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc = pBigBase + 39 ∨ pBigBase + 45 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 46 ∨ pBigBase + 52 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 53 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 59 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 65 ∨ pBigBase + 81 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 83) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 70 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 74) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 1 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 102) := h
      rcases h2 with h | h
      · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.reg 5 = 1
        change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 5 (1 % 2 ^ 64) 5 = 1
        rw [updAtSelf]
      · omega
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc = pBigBase + 15 ∨ pBigBase + 20 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 24 ∨ pBigBase + 27 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 31 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 34 ∨ pBigBase + 37 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 40 ∨
        pBigBase + 43 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 47 ∨ pBigBase + 50 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 54 ∨ pBigBase + 57 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 60 ∨ pBigBase + 63 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 66 ∨ pBigBase + 69 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 70 ∨ pBigBase + 73 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 75 ∨ pBigBase + 78 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 84) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 6 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 10) ∨ (pBigBase + 92 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 94) :=
        h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 79 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 85) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 7 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 11) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 12) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 7 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 10) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 10) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 11) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 79 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 84) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((pBigBase + 82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5
          1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 83)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 7 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 8) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 100 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.askedCount (by omega)
    · intro h
      have h2 : (pBigBase + 84 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 86) := h
      exact absurd h2 (by omega)
    · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
        x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 9 ∨ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
              p_big))).ctlLab).next.pc = pBigBase + 10))
      exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 9 ∨ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
              p_big))).ctlLab).next.pc = pBigBase + 10 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 94))
      exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 94)
      exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ≤ pBigBase + 95) := h
      exact hu.ticketLocks.1 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ≤ pBigBase + 95) := h
      exact hu.ticketLocks.2.1 (by omega)
    · intro h
      have h2 : ((((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc = pBigBase + 96 ∨ (((((u.ctl 0).atJoin (elaborateText
          p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = pBigBase + 97))) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (pBigBase + 98 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = pBigBase + 98) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.ticketLocks.2.2.2.2.2 (by omega)
/-- Act classification at program counter `4` of `p_big`: the taken branch. -/
theorem act_branch4 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = pBigBase + 1)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[1]? = some (.branch (.num 5) 7) := by
    rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 1) = some (.branch 5 7) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  have hreg5 : ((u.ctl 0).atJoin (elaborateText p_big)).reg 5 = 1 :=
    hu.regVals.2.2.2 (Or.inl hpc)
  cases hexec with
  | branchNext _ _ hreg0 =>
    rw [hreg5] at hreg0
    cases hreg0
  | branchTaken _ _ hregn =>
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7)).pc = pBigBase + 3 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 3
      omega
    · unfold PBigPhase
      repeat' apply And.intro
      · exact hu.ended.1
      · exact fun _ => hu.ended.2.1 (by omega)
      · exact fun h => absurd (hu.ended.2.2 h) (by omega)
      · show pBigBase ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
        omega
      · show ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 109
        omega
      · intro c' hc'
        change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7)) c').pc = pBigBase
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          7).pc ≤ pBigBase + 103 then 0 else if ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 104 then
          1 else 0) else 0
        exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        show ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).reg 0 = 0
        exact hu.reg0.1 (by omega)
      · intro h
        have h2 : ((pBigBase + 5 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
            (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 16)
            ∨ (pBigBase + 19 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched
            5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 103)) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 104 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 21 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 24 ∨ pBigBase + 28 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 31 ∨ pBigBase + 38
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ≤ pBigBase + 40 ∨ pBigBase + 44 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 47 ∨ pBigBase + 51 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          7).pc ≤ pBigBase + 54 ∨ pBigBase + 58 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 60 ∨ pBigBase + 64 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 66 ∨ pBigBase + 80
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ≤ pBigBase + 85 ∨ pBigBase + 93 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 94) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 22 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 23 ∨ pBigBase + 29 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 30 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 39 ∨ pBigBase + 45 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          7).pc ≤ pBigBase + 46 ∨ pBigBase + 52 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 53 ∨ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc = pBigBase + 59 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 65
          ∨ pBigBase + 81 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 83) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 70 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 74) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 1 ∨ ((((u.ctl 0).atJoin
            (elaborateText p_big))).branched 5 7).pc = pBigBase + 102) := h
        exact absurd h (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 15 ∨ pBigBase + 20 ≤ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ≤ pBigBase + 24 ∨ pBigBase + 27 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 31 ∨ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc = pBigBase + 34 ∨ pBigBase + 37 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 40 ∨ pBigBase + 43
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ≤ pBigBase + 47 ∨ pBigBase + 50 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 54 ∨ pBigBase + 57 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          7).pc ≤ pBigBase + 60 ∨ pBigBase + 63 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 66 ∨ pBigBase + 69 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 70 ∨ pBigBase + 73
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ≤ pBigBase + 75 ∨ pBigBase + 78 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 84) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 6 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 10) ∨ (pBigBase + 92 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 94) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 79 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 85) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 7 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 11) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 12) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 7 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 10) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 10) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 11) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 79 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 84) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : ((pBigBase + 82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 83)) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 7 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 8) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 100 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc) := h
        exact absurd h2 (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        have h2 : (pBigBase + 84 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 86) := h
        exact absurd h2 (by omega)
      · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
          x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
                p_big))).branched 5 7).pc = pBigBase + 9 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
                = pBigBase + 10))
        exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
                p_big))).branched 5 7).pc = pBigBase + 9 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc
                = pBigBase + 10 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 94))
        exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
                p_big))).branched 5 7).pc = pBigBase + 94)
        exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 95) := h
        exact hu.ticketLocks.1 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc ≤ pBigBase + 95) := h
        exact hu.ticketLocks.2.1 (by omega)
      · intro h
        have h2 : ((((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 96 ∨
          (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 97))) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (pBigBase + 98 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 7).pc = pBigBase + 98) := h
        exact absurd h2 (by omega)
      · intro h
        exact hu.ticketLocks.2.2.2.2.2 (by omega)
end Gabbro.Core.Goal.M1
