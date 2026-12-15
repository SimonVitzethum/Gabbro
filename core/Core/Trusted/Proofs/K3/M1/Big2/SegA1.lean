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
    · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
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
      have h2 : ((8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 16)
          ∨ (22 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1
          (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
          5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 103)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 24 ∨ 31 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 31 ∨ 41 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 40 ∨ 47 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 47 ∨ 54 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 54 ∨ 61 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 60 ∨ 67 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 66 ∨ 83 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 85 ∨ 96 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 94) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (25 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 23 ∨ 32 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 30 ∨ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc = 42 ∨ 48 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 46 ∨ 55 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 53 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc = 62 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 68 ∨ 84 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 83) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = 73 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = 77) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = 4 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = 105) := h
      rcases h2 with h | h
      · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.reg 5 = 1
        change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 5 (1 % 2 ^ 64) 5 = 1
        rw [updAtSelf]
      · omega
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc = 18 ∨ 23 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 24 ∨ 30 ≤ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧
        ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ≤ pBigBase + 31 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
        0).atJoin (elaborateText p_big))).ctlLab).next.pc = 37 ∨ 40 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 40 ∨
        46 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 47 ∨ 53 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 54 ∨ 60 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 60 ∨ 66 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 66 ∨ 72 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 70 ∨ 76 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set
        5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 75 ∨ 81 ≤ ((((u.ctl
        0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 84) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (9 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 10) ∨ (95 ≤ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin
        (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 94) :=
        h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 85) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 11) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
        (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 12) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 10) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 10) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 11) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 84) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : ((85 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5
          1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 83)) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = 10 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
          0).atJoin (elaborateText p_big))).ctlLab).next.pc = 11) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      exact hu.askedCount (by omega)
    · intro h
      have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab).next.pc ≤ pBigBase + 86) := h
      exact absurd h2 (by omega)
    · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
        x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 12 ∨ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
              p_big))).ctlLab).next.pc = 13))
      exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 12 ∨ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
              p_big))).ctlLab).next.pc = 13 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab).next.pc = 97))
      exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
    · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
        x.2 < cell.gen ∨ cell.state ≠ .live ∨
          (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
              p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 97)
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
          (elaborateText p_big))).ctlLab).next.pc = 99 ∨ (((((u.ctl 0).atJoin (elaborateText
          p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab).next.pc = 100))) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (101 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc) := h
      exact absurd h2 (by omega)
    · intro h
      have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 5 1 (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab).next.pc = 101) := h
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
  have hs : pBigS[1]? = some (.branch (.num 5) 6) := by
    rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr (pBigBase + 1) = some (.branch 5 6) := by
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
    have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6)).pc = 6 := rfl
    refine ⟨?_, fun st hst => by cases hst⟩
    refine inv_branch hu rfl rfl ?_ ?_
    · show (u.ctl 0).pc ≤ pBigBase + 3
      omega
    · unfold PBigPhase
      repeat' apply And.intro
      · exact hu.ended.1
      · exact fun _ => hu.ended.2.1 (by omega)
      · exact fun h => absurd (hu.ended.2.2 h) (by omega)
      · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
        omega
      · show ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 109
        omega
      · intro c' hc'
        change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6)) c').pc = pBigBase
        rw [updAtOther _ _ hc']
        exact hu.pcRange.2.2 c' hc'
      · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          6).pc ≤ pBigBase + 103 then 0 else if ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 104 then
          1 else 0) else 0
        exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        show ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).reg 0 = 0
        exact hu.reg0.1 (by omega)
      · intro h
        have h2 : ((8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
            (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 16)
            ∨ (22 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched
            5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 103)) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 24 ∨ 31 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 31 ∨ 41
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ≤ pBigBase + 40 ∨ 47 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 47 ∨ 54 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          6).pc ≤ pBigBase + 54 ∨ 61 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 60 ∨ 67 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 66 ∨ 83
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ≤ pBigBase + 85 ∨ 96 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 94) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (25 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 23 ∨ 32 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 30 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 42 ∨ 48 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          6).pc ≤ pBigBase + 46 ∨ 55 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 53 ∨ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc = 62 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 68
          ∨ 84 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 83) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 73 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 77) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 4 ∨ ((((u.ctl 0).atJoin
            (elaborateText p_big))).branched 5 6).pc = 105) := h
        exact absurd h (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 18 ∨ 23 ≤ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ≤ pBigBase + 24 ∨ 30 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 31 ∨ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc = 37 ∨ 40 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 40 ∨ 46
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ≤ pBigBase + 47 ∨ 53 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 54 ∨ 60 ≤ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5
          6).pc ≤ pBigBase + 60 ∨ 66 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl
          0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 66 ∨ 72 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 70 ∨ 76
          ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ≤ pBigBase + 75 ∨ 81 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
          ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 84) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (9 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 10) ∨ (95 ≤ ((((u.ctl 0).atJoin (elaborateText
          p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 94) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 85) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 11) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 12) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 10) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 10) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 11) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 84) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : ((85 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 83)) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 10 ∨
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 11) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc) := h
        exact absurd h2 (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 86) := h
        exact absurd h2 (by omega)
      · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
          x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
                p_big))).branched 5 6).pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
                = 13))
        exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
                p_big))).branched 5 6).pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc
                = 13 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 97))
        exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
                p_big))).branched 5 6).pc = 97)
        exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 95) := h
        exact hu.ticketLocks.1 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc ≤ pBigBase + 95) := h
        exact hu.ticketLocks.2.1 (by omega)
      · intro h
        have h2 : ((((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 99 ∨
          (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 100))) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (101 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc) := h
        exact absurd h2 (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).branched 5 6).pc = 101) := h
        exact absurd h2 (by omega)
      · intro h
        exact hu.ticketLocks.2.2.2.2.2 (by omega)
end Gabbro.Core.Goal.M1
