module

public import Core.Trusted.Proofs.K3.M1.ProbA.EndsSeg

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The segment invariant along arbitrary adversary histories at `p_ends`:
  acting-step reference forms by address, transport of the invariant when the
  segment only grows by a choice that changes neither control nor counters,
  and the acting-step case.
-/

/-- The reference step of an acting step at `p_ends`, by address: none except
    at the ask, the send and the stop. -/
theorem ends_act_r_form {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : InvEnds u)
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    ((u.ctl 0).pc = 3 → r = none) ∧ ((u.ctl 0).pc = 4 → r = none) ∧
    ((u.ctl 0).pc = 5 → r = none) ∧ ((u.ctl 0).pc = 7 → r = none) ∧
    ((u.ctl 0).pc = 8 → ∃ m ch rel au, r = some (.send 0 m ch rel au)) ∧
    ((u.ctl 0).pc = 9 → r = none) := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((3 : Nat) = 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun _ => rfl, fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((4 : Nat) = 2) by omega, show ¬((4 : Nat) = 3) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl,
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
        show ¬((5 : Nat) = 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ _ =>
        refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
          fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl,
          fun hcon => absurd (hpc.symm.trans hcon) (by omega),
          fun hcon => absurd (hpc.symm.trans hcon) (by omega),
          fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
      | branchNext _ _ _ =>
        refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
          fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl,
          fun hcon => absurd (hpc.symm.trans hcon) (by omega),
          fun hcon => absurd (hpc.symm.trans hcon) (by omega),
          fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((6 : Nat) = 2) by omega, show ¬((6 : Nat) = 3) by omega,
        show ¬((6 : Nat) = 4) by omega, show ¬((6 : Nat) = 5) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((7 : Nat) = 2) by omega, show ¬((7 : Nat) = 3) by omega,
        show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
        show ¬((7 : Nat) = 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl,
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 2) by omega, show ¬((8 : Nat) = 3) by omega,
        show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega,
        show ¬((8 : Nat) = 6) by omega, show ¬((8 : Nat) = 7) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun _ => ⟨_, _, _, _, rfl⟩,
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 2) by omega, show ¬((9 : Nat) = 3) by omega,
        show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega,
        show ¬((9 : Nat) = 6) by omega, show ¬((9 : Nat) = 7) by omega,
        show ¬((9 : Nat) = 8) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl⟩
    · rw [hend8] at hended
      cases hended

/-- An acting step at an address other than the stop does not end the context. -/
theorem ends_act_ended {hw : Hw} {u v : CSys} {r : Option Step} {vv : Bool}
    {d cell w : Nat} {rd : Bool} (hu : InvEnds u)
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
      (some (.act 0 r vv d cell w rd)) v)
    (hpcne : (u.ctl 0).pc ≠ 6) :
    v.ref.ended 0 = u.ref.ended 0 := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend8, -⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((3 : Nat) = 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((4 : Nat) = 2) by omega, show ¬((4 : Nat) = 3) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((5 : Nat) = 2) by omega, show ¬((5 : Nat) = 3) by omega,
        show ¬((5 : Nat) = 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ _ => rfl
      | branchNext _ _ _ => rfl
    · exact absurd hpc hpcne
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((7 : Nat) = 2) by omega, show ¬((7 : Nat) = 3) by omega,
        show ¬((7 : Nat) = 4) by omega, show ¬((7 : Nat) = 5) by omega,
        show ¬((7 : Nat) = 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((8 : Nat) = 2) by omega, show ¬((8 : Nat) = 3) by omega,
        show ¬((8 : Nat) = 4) by omega, show ¬((8 : Nat) = 5) by omega,
        show ¬((8 : Nat) = 6) by omega, show ¬((8 : Nat) = 7) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬((9 : Nat) = 2) by omega, show ¬((9 : Nat) = 3) by omega,
        show ¬((9 : Nat) = 4) by omega, show ¬((9 : Nat) = 5) by omega,
        show ¬((9 : Nat) = 6) by omega, show ¬((9 : Nat) = 7) by omega,
        show ¬((9 : Nat) = 8) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hend8] at hended
      cases hended

end Gabbro.Core.Goal.M1
