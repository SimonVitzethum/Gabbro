module

public import Core.Trusted.Proofs.K3.M1.ProbA.EndsProb
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Acting-step facts and the segment invariant for arbitrary adversaries at
  `p_ends`: an acting step's reference step and successor address by the
  current address, and, along the history up to the first crash or fault,
  the address-wise bounds on acting steps, the asked/received counters and
  the absence of forced exits.
-/

/-- The acting choice at an address of `p_ends` steps to the successor address
    and with the reference step the instruction names. -/
theorem ends_act_facts {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w rd : Nat} (hu : InvEnds u)
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    (r = none ∨ (∃ q, r = some (.ask 0 q)) ∨
      (∃ m ch rel au, r = some (.send 0 m ch rel au)) ∨ r = some (.endCtx 0)) ∧
    ((u.ctl 0).pc = 2 → (v.ctl 0).pc = 3 ∧ ∃ q, r = some (.ask 0 q)) ∧
    ((u.ctl 0).pc = 3 → (v.ctl 0).pc = 4) ∧
    ((u.ctl 0).pc = 4 → (v.ctl 0).pc = 5) ∧
    ((u.ctl 0).pc = 5 → ((u.ctl 0).reg 2 = 0 → (v.ctl 0).pc = 6) ∧
      ((u.ctl 0).reg 2 ≠ 0 → (v.ctl 0).pc = 7)) ∧
    ((u.ctl 0).pc = 6 → (v.ctl 0).pc = 6 ∧ r = some (.endCtx 0)) ∧
    ((u.ctl 0).pc = 7 → (v.ctl 0).pc = 8) ∧
    ((u.ctl 0).pc = 8 → (v.ctl 0).pc = 9) ∧
    ((u.ctl 0).pc = 9 → (v.ctl 0).pc = 7) ∧
    ((u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 7 →
      (v.ctl 0).msg 1 = newestReceived u.ref 0 0) := by
  obtain ⟨hcore, -, -, hreg0, -, hphase⟩ := hu
  have hreg0A : ((u.ctl 0).atJoin (elaborateText p_ends)).reg 0 = 0 := hreg0
  have hpcA : ((u.ctl 0).atJoin (elaborateText p_ends)).pc = (u.ctl 0).pc := rfl
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
    · -- ask at `2`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inr (Or.inl ⟨_, rfl⟩), fun _ => ⟨?_, ⟨_, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 3
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        rcases hcon with hcon | hcon <;>
          exact absurd (hpc.symm.trans hcon) (by omega)
    · -- take at `3`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((3 : Nat) = 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inl rfl, ?_, fun _ => ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 4
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 8
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro _
        show upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
          (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = _
        rw [updAtSelf, hreg0A]
    · -- message payload at `4`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((4 : Nat) = 2) by omega, show ¬((4 : Nat) = 3) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inl rfl, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 5
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        rcases hcon with hcon | hcon <;>
          exact absurd (hpc.symm.trans hcon) (by omega)
    · -- branch at `5`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
        show ¬((5 : Nat) = 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ hreg =>
        have hreg2ne : (u.ctl 0).reg 2 ≠ 0 := hreg
        refine ⟨Or.inl rfl, ?_, ?_, ?_, fun _ => ⟨?_, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro h0
          exact absurd h0 hreg2ne
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          rcases hcon with hcon | hcon <;>
            exact absurd (hpc.symm.trans hcon) (by omega)
      | branchNext _ _ hreg =>
        have hreg20 : (u.ctl 0).reg 2 = 0 := hreg
        refine ⟨Or.inl rfl, ?_, ?_, ?_, fun _ => ⟨fun _ => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 6
          rw [hpcA, hpc]
        · intro hne
          exact absurd hreg20 hne
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          rcases hcon with hcon | hcon <;>
            exact absurd (hpc.symm.trans hcon) (by omega)
    · -- stop at `6`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((6 : Nat) = 2) by omega, show ¬((6 : Nat) = 3) by omega,
        show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_, fun _ => ⟨?_, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · exact hpc
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        rcases hcon with hcon | hcon <;>
          exact absurd (hpc.symm.trans hcon) (by omega)
    · -- loop take at `7`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((7 : Nat) = 2) by omega, show ¬((7 : Nat) = 3) by omega,
        show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
        show ¬((7 : Nat) = 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 8
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro _
        show upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
          (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = _
        rw [updAtSelf, hreg0A]
    · -- send at `8`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 2) by omega, show ¬((8 : Nat) = 3) by omega,
        show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega,
        show ¬((8 : Nat) = 6) by omega, show ¬((8 : Nat) = 7) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)), ?_, ?_, ?_, ?_, ?_, ?_,
        fun _ => ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = 9
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        rcases hcon with hcon | hcon <;>
          exact absurd (hpc.symm.trans hcon) (by omega)
    · -- jump at `9`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 2) by omega, show ¬((9 : Nat) = 3) by omega,
        show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega,
        show ¬((9 : Nat) = 6) by omega, show ¬((9 : Nat) = 7) by omega,
        show ¬((9 : Nat) = 8) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · rfl
      · intro hcon
        rcases hcon with hcon | hcon <;>
          exact absurd (hpc.symm.trans hcon) (by omega)
    · rw [hend8] at hended
      cases hended

end Gabbro.Core.Goal.M1
