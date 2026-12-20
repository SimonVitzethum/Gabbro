module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSeg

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
    ((u.ctl 0).pc = pEndsD.length + 1 → r = none) ∧ ((u.ctl 0).pc = pEndsD.length + 2 → r = none) ∧
    ((u.ctl 0).pc = pEndsD.length + 3 → r = none) ∧ ((u.ctl 0).pc = pEndsD.length + 5 → r = none) ∧
    ((u.ctl 0).pc = pEndsD.length + 6 → ∃ m ch rel au, r = some (.send 0 m ch rel au)) ∧
    ((u.ctl 0).pc = pEndsD.length + 7 → r = none) := by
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
      simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun _ => rfl, fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl,
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega), fun _ => rfl,
        fun hcon => absurd (hpc.symm.trans hcon) (by omega),
        fun hcon => absurd (hpc.symm.trans hcon) (by omega)⟩
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte,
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
      simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
    (hpcne : (u.ctl 0).pc ≠ pEndsD.length + 4) :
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
      simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec with
      | branchTaken _ _ _ => rfl
      | branchNext _ _ _ => rfl
    · exact absurd hpc hpcne
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte,
        Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      rfl
    · rw [hend8] at hended
      cases hended


/-- Transport of the segment invariant when the appended choice changes
    neither control, ended flag, newest answer nor the three counters. -/
theorem endsSegInv_transport {u0 : CSys} {h0 : List Choice} {ch : Choice}
    (ih : EndsSegInv u0 h0) (hseg0 : beforeHw h0 = h0)
    (hctl : ch.2.ctl = (lastState u0 h0).ctl)
    (hended : ch.2.ref.ended 0 = (lastState u0 h0).ref.ended 0)
    (hnewest : newestReceived ch.2.ref 0 0 = newestReceived (lastState u0 h0).ref 0 0)
    (hInv : InvEnds ch.2)
    (hacts : actsCount 0 (h0 ++ [ch]) = actsCount 0 h0)
    (hasks : asksBy 0 0 (h0 ++ [ch]) = asksBy 0 0 h0)
    (hrecvs : recvsBy 0 0 (h0 ++ [ch]) = recvsBy 0 0 h0)
    (hchform : ∀ x y vv d cell w rd, ch.1 ≠ some (.act x (some (.preempt x y)) vv d cell w rd))
    (happend : beforeHw (h0 ++ [ch]) = h0 ++ [ch]) :
    EndsSegInv u0 (h0 ++ [ch]) := by
  obtain ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
    hendMem, hnoPre, hasksLe, hrecvsLe⟩ := ih
  rw [hseg0] at hinv0 hpc2acts hpc3acts hpc4acts hpc5acts hpc6actsF hpc6actsT hpc2new hendMem hnoPre hasksLe hrecvsLe
  have hlast : lastState u0 (h0 ++ [ch]) = ch.2 := by
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
  have hpcEq : (ch.2.ctl 0).pc = ((lastState u0 h0).ctl 0).pc :=
    congrArg Ctl.pc (congrFun hctl 0)
  simp only [EndsSegInv, happend, hlast]
  refine ⟨hInv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpc
    rw [hpcEq] at hpc
    rw [hacts]
    exact hpc2acts hpc
  · intro hpc
    rw [hpcEq] at hpc
    rw [hacts]
    exact hpc3acts hpc
  · intro hpc
    rw [hpcEq] at hpc
    rw [hacts]
    exact hpc4acts hpc
  · intro hpc
    rw [hpcEq] at hpc
    rw [hacts]
    exact hpc5acts hpc
  · intro hpc
    obtain ⟨hpc1, hend1⟩ := hpc
    rw [hpcEq] at hpc1
    rw [hended] at hend1
    rw [hacts]
    exact hpc6actsF ⟨hpc1, hend1⟩
  · intro hpc
    obtain ⟨hpc1, hend1⟩ := hpc
    rw [hpcEq] at hpc1
    rw [hended] at hend1
    rw [hacts]
    exact hpc6actsT ⟨hpc1, hend1⟩
  · intro hpc
    rw [hpcEq] at hpc
    obtain ⟨hnew1, hask1⟩ := hpc2new hpc
    exact ⟨hnewest.trans hnew1, hasks.trans hask1⟩
  · intro hend
    rw [hended] at hend
    obtain ⟨ch', hmem, vv, d, cell, w, rd, hform⟩ := hendMem hend
    exact ⟨ch', List.mem_append_left _ hmem, vv, d, cell, w, rd, hform⟩
  · intro ch' hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · intro x y vv d cell w rd
      exact hnoPre ch' hmem x y vv d cell w rd
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact hchform
  · rw [hasks]
    exact hasksLe
  · rw [hrecvs]
    exact hrecvsLe

end Gabbro.Core.Goal.M1
