module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsProb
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
    {d cell w : Nat} {rd : Bool} (hu : InvEnds u)
    (hs : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw u
      (some (.act 0 r vv d cell w rd)) v) :
    (r = none ∨ (∃ q, r = some (.ask 0 q)) ∨
      (∃ m ch rel au, r = some (.send 0 m ch rel au)) ∨ r = some (.endCtx 0)) ∧
    ((u.ctl 0).pc = pEndsD.length → (v.ctl 0).pc = pEndsD.length + 1 ∧ ∃ q, r = some (.ask 0 q) ∧ q = (u.ctl 0).reg 0) ∧
    ((u.ctl 0).pc = pEndsD.length + 1 → (v.ctl 0).pc = pEndsD.length + 2) ∧
    ((u.ctl 0).pc = pEndsD.length + 2 → (v.ctl 0).pc = pEndsD.length + 3) ∧
    ((u.ctl 0).pc = pEndsD.length + 3 → ((u.ctl 0).reg 2 = 0 → (v.ctl 0).pc = pEndsD.length + 4) ∧
      ((u.ctl 0).reg 2 ≠ 0 → (v.ctl 0).pc = pEndsD.length + 5)) ∧
    ((u.ctl 0).pc = pEndsD.length + 4 → (v.ctl 0).pc = pEndsD.length + 4 ∧ r = some (.endCtx 0)) ∧
    ((u.ctl 0).pc = pEndsD.length + 5 → (v.ctl 0).pc = pEndsD.length + 6) ∧
    ((u.ctl 0).pc = pEndsD.length + 6 → (v.ctl 0).pc = pEndsD.length + 7) ∧
    ((u.ctl 0).pc = pEndsD.length + 7 → (v.ctl 0).pc = pEndsD.length + 5) ∧
    ((u.ctl 0).pc = pEndsD.length + 1 ∨ (u.ctl 0).pc = pEndsD.length + 5 →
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
      refine ⟨Or.inr (Or.inl ⟨_, rfl⟩), fun _ => ⟨?_, ⟨_, rfl, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 1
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
        exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega))
          (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · -- take at `3`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 1 = pEndsD.length) by omega, ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inl rfl, ?_, fun _ => ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 2
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · rename_i hcon7
        exact absurd (hpc.symm.trans hcon7) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact hcon.elim (fun _ => by
          show upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = _
          rw [updAtSelf, hreg0A]) (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · -- message payload at `4`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 2 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 2 = pEndsD.length + 1) by omega,
        ↓reduceIte, Option.some.injEq] at hinstr
      subst hinstr
      cases hexec
      refine ⟨Or.inl rfl, ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 3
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
        exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega))
          (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · -- branch at `5`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 3 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 3 = pEndsD.length + 2) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
          exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega)) (fun h7 => absurd (hpc.symm.trans h7) (by omega))
      | branchNext _ _ hreg =>
        have hreg20 : (u.ctl 0).reg 2 = 0 := hreg
        refine ⟨Or.inl rfl, ?_, ?_, ?_, fun _ => ⟨fun _ => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact absurd (hpc.symm.trans hcon) (by omega)
        · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 4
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
          exact absurd (hpc.symm.trans hcon) (by omega)
        · intro hcon
          exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega)) (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · -- stop at `6`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 4 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 2) by omega,
        show ¬(pEndsD.length + 4 = pEndsD.length + 3) by omega, ↓reduceIte,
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
        exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega))
          (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · -- loop take at `7`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 5 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 5 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 5 = pEndsD.length + 4) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 6
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega)) (fun _ => by
          show upd ((u.ctl 0).atJoin (elaborateText p_ends)).msg 1
            (newestReceived u.ref 0 (((u.ctl 0).atJoin (elaborateText p_ends)).reg 0)) 1 = _
          rw [updAtSelf, hreg0A])
    · -- send at `8`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 6 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 6 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 4) by omega,
        show ¬(pEndsD.length + 6 = pEndsD.length + 5) by omega, ↓reduceIte,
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
      · show ((u.ctl 0).atJoin (elaborateText p_ends)).pc + 1 = pEndsD.length + 7
        rw [hpcA, hpc]
      · intro hcon
        exact absurd (hpc.symm.trans hcon) (by omega)
      · intro hcon
        exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega))
          (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · -- jump at `9`
      rw [hpc, ends_instr_elab] at hinstr
      simp only [show ¬(pEndsD.length + 7 = pEndsD.length) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 1) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 2) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 3) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 4) by omega, show ¬(pEndsD.length + 7 = pEndsD.length + 5) by omega,
        show ¬(pEndsD.length + 7 = pEndsD.length + 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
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
        exact hcon.elim (fun h3 => absurd (hpc.symm.trans h3) (by omega))
          (fun h7 => absurd (hpc.symm.trans h7) (by omega))
    · rw [hend8] at hended
      cases hended


/-- A choice that is not by hardware has positive predicate for `beforeHw`. -/
theorem notByHardware_pos {ch : Choice} (h : ¬ ch.byHardware) : (!ch.byHardware) = true := by
  cases hb : ch.byHardware with
  | false => rfl
  | true => exact absurd hb h

/-- A choice that is by hardware has negative predicate for `beforeHw`. -/
theorem byHardware_neg {ch : Choice} (h : ch.byHardware) : ¬ ((!ch.byHardware) = true) := by
  rw [h]
  intro hcon
  cases hcon

/-- With no hardware choice in the history, `beforeHw` is the history. -/
theorem beforeHw_eq_of_none {h : List Choice} (hh : ∀ ch ∈ h, ¬ ch.byHardware) :
    beforeHw h = h := by
  have hpos : ∀ ch ∈ h, (!ch.byHardware) = true :=
    fun ch hch => notByHardware_pos (hh ch hch)
  have htw := List.takeWhile_append_of_pos (p := fun ch => !ch.byHardware) (l₁ := h)
    (l₂ := []) hpos
  simp only [List.append_nil, List.takeWhile_nil, List.append_nil] at htw
  exact htw

/-- Appending a non-hardware choice to a history without one extends `beforeHw`. -/
theorem beforeHw_append_of_none {h : List Choice} {c : Choice}
    (hh : ∀ ch ∈ h, ¬ ch.byHardware) (hc : ¬ c.byHardware) :
    beforeHw (h ++ [c]) = beforeHw h ++ [c] := by
  have hpos : ∀ ch ∈ h, (!ch.byHardware) = true :=
    fun ch hch => notByHardware_pos (hh ch hch)
  have htw := List.takeWhile_append_of_pos (p := fun ch => !ch.byHardware) (l₁ := h)
    (l₂ := [c]) hpos
  rw [beforeHw_eq_of_none hh]
  show (h ++ [c]).takeWhile (fun ch => !ch.byHardware) = h ++ [c]
  have htw2 : ([c] : List Choice).takeWhile (fun ch => !ch.byHardware) = [c] := by
    rw [List.takeWhile_cons_of_pos (p := fun ch => !ch.byHardware) (a := c) (l := [])
      (notByHardware_pos hc), List.takeWhile_nil]
  rw [htw, htw2]

/-- Appending a hardware choice to a history without one does not extend
    `beforeHw`. -/
theorem beforeHw_append_of_byHw_choice {h : List Choice} {c : Choice}
    (hh : ∀ ch ∈ h, ¬ ch.byHardware) (hc : c.byHardware) :
    beforeHw (h ++ [c]) = beforeHw h := by
  have hlen : ((h.takeWhile fun ch => !ch.byHardware).length) = h.length := by
    have heq := beforeHw_eq_of_none hh
    unfold beforeHw at heq
    rw [heq]
  show (h ++ [c]).takeWhile (fun ch => !ch.byHardware) =
    h.takeWhile (fun ch => !ch.byHardware)
  have htake : h.takeWhile (fun ch => !ch.byHardware) = h := beforeHw_eq_of_none hh
  have htw2 : ([c] : List Choice).takeWhile (fun ch => !ch.byHardware) = [] := by
    rw [List.takeWhile_cons_of_neg (p := fun ch => !ch.byHardware) (a := c) (l := [])
      (byHardware_neg hc)]
  rw [List.takeWhile_append, if_pos hlen, htake, htw2]
  simp only [List.append_nil]

/-- Appending to a history that already has a hardware choice does not extend
    `beforeHw`. -/
theorem pos_of_mem_takeWhile {α : Type} {p : α → Bool} {a : α} {l : List α}
    (h : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [List.takeWhile_cons_of_pos hx, List.mem_cons] at h
      rcases h with rfl | h
      · exact hx
      · exact ih h
    · simp only [List.takeWhile_cons_of_neg hx, List.not_mem_nil, or_false] at h

theorem beforeHw_append_of_byHw_mem {h : List Choice} {c : Choice}
    (hh : ∃ ch ∈ h, ch.byHardware) :
    beforeHw (h ++ [c]) = beforeHw h := by
  have hnotlen : ¬ ((h.takeWhile fun ch => !ch.byHardware).length = h.length) := by
    intro hlen
    obtain ⟨ch, hchmem, hchby⟩ := hh
    have hEq := List.takeWhile_append_dropWhile (p := fun ch => !ch.byHardware) (l := h)
    have hdrop0 : (h.dropWhile fun ch => !ch.byHardware).length = 0 := by
      have hl := congrArg List.length hEq
      simp only [List.length_append] at hl
      omega
    have hdrop : h.dropWhile (fun ch => !ch.byHardware) = [] :=
      List.length_eq_zero_iff.mp hdrop0
    have htake : h.takeWhile (fun ch => !ch.byHardware) = h := by
      rw [hdrop, List.append_nil] at hEq
      exact hEq
    have hmem : ch ∈ h.takeWhile (fun ch => !ch.byHardware) := by
      rw [htake]
      exact hchmem
    have hpos := pos_of_mem_takeWhile hmem
    rw [hchby] at hpos
    cases hpos
  show (h ++ [c]).takeWhile (fun ch => !ch.byHardware) =
    h.takeWhile (fun ch => !ch.byHardware)
  rw [List.takeWhile_append, if_neg hnotlen]

/-- Acting steps in an appended acting choice. -/
theorem actsCount_append (h : List Choice) (ch : Choice) (c : Ctx) :
    actsCount c (h ++ [ch]) = actsCount c h +
      (match ch.1 with
        | some (.act c' ..) => if c' = c then 1 else 0
        | _ => 0) := by
  obtain ⟨e, s⟩ := ch
  cases e with
  | none => simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
  | some ev =>
    cases ev with
    | act c' r vv d cell w rd =>
      by_cases hc : c' = c
      · subst hc
        simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
      · simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil, List.length_cons, List.length_nil, hc, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
    | env r => simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
    | spec c' pc n cell w sc ds =>
      simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
    | noise cell w =>
      simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
    | glitch c' pc r' v cap =>
      simp only [actsCount, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]

/-- Asked questions in an appended choice. -/
theorem asksBy_append (h : List Choice) (ch : Choice) (c : Ctx) (q : Nat) :
    asksBy c q (h ++ [ch]) = asksBy c q h +
      (CEv.emit ch.1).countP fun st => match st with
        | .ask c' q' => c' == c && q' == q
        | _ => false := by
  obtain ⟨e, s⟩ := ch
  simp only [asksBy, List.flatMap_append, List.countP_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- Received answers in an appended choice. -/
theorem recvsBy_append (h : List Choice) (ch : Choice) (c : Ctx) (q : Nat) :
    recvsBy c q (h ++ [ch]) = recvsBy c q h +
      (CEv.emit ch.1).countP fun st => match st with
        | .recv c' m => c' == c && m.qid == q
        | _ => false := by
  obtain ⟨e, s⟩ := ch
  simp only [recvsBy, List.flatMap_append, List.countP_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- The segment invariant of `p_ends` along a history: the invariant at the
    state before the first hardware choice, the address-wise acting-step
    bounds, the asked/received counters, no forced exit in the segment, and
    an end witness exactly when the segment state has ended. -/
def EndsSegInv (u0 : CSys) (h : List Choice) : Prop :=
  InvEnds (lastState u0 (beforeHw h)) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length → actsCount 0 (beforeHw h) = 0) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length + 1 → actsCount 0 (beforeHw h) ≤ 1) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length + 2 → actsCount 0 (beforeHw h) ≤ 2) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length + 3 → actsCount 0 (beforeHw h) ≤ 3) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length + 4 ∧
      (lastState u0 (beforeHw h)).ref.ended 0 = false → actsCount 0 (beforeHw h) ≤ 4) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length + 4 ∧
      (lastState u0 (beforeHw h)).ref.ended 0 = true → actsCount 0 (beforeHw h) ≤ 5) ∧
  (((lastState u0 (beforeHw h)).ctl 0).pc = pEndsD.length →
    newestReceived (lastState u0 (beforeHw h)).ref 0 0 = none ∧
      asksBy 0 0 (beforeHw h) = 0) ∧
  ((lastState u0 (beforeHw h)).ref.ended 0 = true →
    ∃ ch ∈ beforeHw h, ∃ vv d cell w rd,
      ch.1 = some (.act 0 (some (.endCtx 0)) vv d cell w rd)) ∧
  (∀ ch ∈ beforeHw h, ∀ x y vv d cell w rd,
    ch.1 ≠ some (.act x (some (.preempt x y)) vv d cell w rd)) ∧
  asksBy 0 0 (beforeHw h) ≤ 1 ∧ recvsBy 0 0 (beforeHw h) ≤ 1

end Gabbro.Core.Goal.M1
