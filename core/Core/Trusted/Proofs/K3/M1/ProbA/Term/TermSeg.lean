module

public import Core.Trusted.Proofs.K3.M1.ProbA.Term.TermClass
public import Core.Trusted.Proofs.K3.M1.ProbA.EndsSeg

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The segment invariant of `p_term`: the reachable-state invariant at the
  segment state, the acting-step count plus the remaining acting steps from
  the segment state bounded by `65`, an end witness exactly when the segment
  state has ended, and no forced exit (preemption) in the segment. The
  remaining steps are read off the address and the loop counter.
-/

/-- The maximum number of further acting steps from a state of `p_term`. -/
def termRem (u : CSys) : Nat :=
  if u.ref.ended 0 then 0
  else if (u.ctl 0).pc = 3 then 65
  else if (u.ctl 0).pc = 4 then 64
  else if (u.ctl 0).pc = 5 then 63
  else if (u.ctl 0).pc = 6 then 62
  else if (u.ctl 0).pc = 7 then 61 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 8 then 60 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 9 then 59 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 10 then 58 - 6 * (u.ctl 0).reg 3
  else if (u.ctl 0).pc = 11 then 3 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = 12 then 2 + 6 * (10 - (u.ctl 0).reg 3)
  else if (u.ctl 0).pc = 13 then 1
  else 65

theorem termRem_ended {u : CSys} (hend : u.ref.ended 0 = true) : termRem u = 0 := by
  simp only [termRem, hend, ↓reduceIte]

theorem termRem_pc3 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 3) :
    termRem u = 65 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true, ↓reduceIte]

theorem termRem_pc4 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 4) :
    termRem u = 64 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((4 : Nat) = 3) by omega, ↓reduceIte]

theorem termRem_pc5 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 5) :
    termRem u = 63 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((5 : Nat) = 3) by omega, show ¬((5 : Nat) = 4) by omega, ↓reduceIte]

theorem termRem_pc6 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 6) :
    termRem u = 62 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((6 : Nat) = 3) by omega, show ¬((6 : Nat) = 4) by omega,
    show ¬((6 : Nat) = 5) by omega, ↓reduceIte]

theorem termRem_pc7 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 7) :
    termRem u = 61 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((7 : Nat) = 3) by omega, show ¬((7 : Nat) = 4) by omega,
    show ¬((7 : Nat) = 5) by omega, show ¬((7 : Nat) = 6) by omega, ↓reduceIte]

theorem termRem_pc8 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 8) :
    termRem u = 60 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((8 : Nat) = 3) by omega, show ¬((8 : Nat) = 4) by omega,
    show ¬((8 : Nat) = 5) by omega, show ¬((8 : Nat) = 6) by omega,
    show ¬((8 : Nat) = 7) by omega, ↓reduceIte]

theorem termRem_pc9 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 9) :
    termRem u = 59 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((9 : Nat) = 3) by omega, show ¬((9 : Nat) = 4) by omega,
    show ¬((9 : Nat) = 5) by omega, show ¬((9 : Nat) = 6) by omega,
    show ¬((9 : Nat) = 7) by omega, show ¬((9 : Nat) = 8) by omega, ↓reduceIte]

theorem termRem_pc10 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 10) :
    termRem u = 58 - 6 * (u.ctl 0).reg 3 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((10 : Nat) = 3) by omega, show ¬((10 : Nat) = 4) by omega,
    show ¬((10 : Nat) = 5) by omega, show ¬((10 : Nat) = 6) by omega,
    show ¬((10 : Nat) = 7) by omega, show ¬((10 : Nat) = 8) by omega,
    show ¬((10 : Nat) = 9) by omega, ↓reduceIte]

theorem termRem_pc11 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 11) :
    termRem u = 3 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((11 : Nat) = 3) by omega, show ¬((11 : Nat) = 4) by omega,
    show ¬((11 : Nat) = 5) by omega, show ¬((11 : Nat) = 6) by omega,
    show ¬((11 : Nat) = 7) by omega, show ¬((11 : Nat) = 8) by omega,
    show ¬((11 : Nat) = 9) by omega, show ¬((11 : Nat) = 10) by omega, ↓reduceIte]

theorem termRem_pc12 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 12) :
    termRem u = 2 + 6 * (10 - (u.ctl 0).reg 3) := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((12 : Nat) = 3) by omega, show ¬((12 : Nat) = 4) by omega,
    show ¬((12 : Nat) = 5) by omega, show ¬((12 : Nat) = 6) by omega,
    show ¬((12 : Nat) = 7) by omega, show ¬((12 : Nat) = 8) by omega,
    show ¬((12 : Nat) = 9) by omega, show ¬((12 : Nat) = 10) by omega,
    show ¬((12 : Nat) = 11) by omega, ↓reduceIte]

theorem termRem_pc13 {u : CSys} (hend : u.ref.ended 0 = false) (hpc : (u.ctl 0).pc = 13) :
    termRem u = 1 := by
  simp only [termRem, hend, hpc, Bool.false_eq_true,
    show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
    show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
    show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
    show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
    show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte]

/-- The segment invariant of `p_term` along a history: the reachable-state
    invariant at the segment state, acting steps done plus remaining acting
    steps bounded by `65`, an end witness exactly when ended, and no forced
    exit in the segment. -/
def TermSegInv (u0 : CSys) (h : List Choice) : Prop :=
  TermInv (lastState u0 (beforeHw h)) ∧
  actsCount 0 (beforeHw h) + termRem (lastState u0 (beforeHw h)) ≤ 65 ∧
  ((lastState u0 (beforeHw h)).ref.ended 0 = true →
    ∃ ch ∈ beforeHw h, ∃ vv d cell w rd,
      ch.1 = some (.act 0 (some (.endCtx 0)) vv d cell w rd)) ∧
  (∀ ch ∈ beforeHw h, ∀ x y vv d cell w rd,
    ch.1 ≠ some (.act x (some (.preempt x y)) vv d cell w rd))

/-- The segment invariant after an acting step. -/
theorem termSegInv_act {u0 : CSys} {h0 : List Choice} {hw : Hw} (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) (ih : TermSegInv u0 h0) (hseg0 : beforeHw h0 = h0)
    {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool} {v : CSys}
    (hstep : CStep (elaborateText p_term) (Decl.ofText p_term) hw (lastState u0 h0)
      (some (.act 0 r vv d cell w rd)) v) :
    TermSegInv u0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) := by
  obtain ⟨hinv0, hbound, hendMem, hnoPre⟩ := ih
  rw [hseg0] at hinv0 hbound hendMem hnoPre
  have hinv0' : TermInv (lastState u0 h0) := hinv0
  have hclass := term_class hf hc hinv0 hstep
  have hact := hclass.2.1 r vv d cell w rd rfl
  have hactsEq : actsCount 0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
      actsCount 0 h0 + 1 := by
    rw [actsCount_append]
    rfl
  have hpre : ∀ x y vv' d' cell' w' rd',
      (some (.act 0 r vv d cell w rd) : Option CEv) ≠
        some (.act x (some (.preempt x y)) vv' d' cell' w' rd') := by
    intro x y vv' d' cell' w' rd' hcon
    simp only [Option.some.injEq, CEv.act.injEq] at hcon
    obtain ⟨-, hrEq, -⟩ := hcon
    rcases hact.1 with h | ⟨q, h⟩ | h <;> rw [h] at hrEq <;> cases hrEq
  have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := by
    intro ch hch hchby
    have hmem : ch ∈ beforeHw h0 := by
      rw [hseg0]
      exact hch
    have hpos := pos_of_mem_takeWhile hmem
    rw [hchby] at hpos
    cases hpos
  have happend : beforeHw (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) =
      h0 ++ [(some (.act 0 r vv d cell w rd), v)] := by
    have hnb : ¬ Choice.byHardware (some (.act 0 r vv d cell w rd), v) := by
      simp only [Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
    rw [beforeHw_append_of_none hnone hnb, hseg0]
  have hlast : lastState u0 (h0 ++ [(some (.act 0 r vv d cell w rd), v)]) = v := by
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
  have hphase0 := hinv0'.2.2.2.2.2
  simp only [TermSegInv, happend, hlast]
  rcases hphase0 with ⟨hpc, -, -, hendP, -⟩ | ⟨hpc, -, -, hendP, -⟩ |
    ⟨hpc, -, -, hendP, -⟩ | ⟨hpc, -, -, hendP, h3z, -, -, -⟩ |
    ⟨hpc, -, -, hendP, h3le, -, -, -⟩ | ⟨hpc, -, -, hendP, h3le, -, -, -⟩ |
    ⟨hpc, -, -, hendP, h3le, -, -, -⟩ | ⟨hpc, -, -, hendP, h3le, -, -, -⟩ |
    ⟨hpc, -, -, hendP, h3le, -, -, -⟩ | ⟨hpc, -, -, hendP, h3le, -, -, -⟩ |
    ⟨hpc, -, -, hendP, h3le, -, -, -⟩ | ⟨hpc, -, -, hendP, -, -, -, -⟩
  · -- ask `3 → 4`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc4 hvended (by omega), termRem_pc3 hendP hpc]
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- const `4 → 5`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc5 hvended (by omega), termRem_pc4 hendP hpc]
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- const `5 → 6`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc6 hvended (by omega), termRem_pc5 hendP hpc]
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- const `6 → 7`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
      hact.2.2.2.1.2 (by omega)
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc7 hvended (by omega), termRem_pc6 hendP hpc, hvreg3, h3z]
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- take `7 → 8`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
      hact.2.2.2.1.2 (by omega)
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc8 hvended (by omega), termRem_pc7 hendP hpc, hvreg3,
          Nat.add_comm (60 - 6 * ((lastState u0 h0).ctl 0).reg 3) 1,
          ← Nat.add_sub_assoc (show 6 * ((lastState u0 h0).ctl 0).reg 3 ≤ 60 from
            le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)) 1]
        exact Nat.le_refl _
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- msgPayload `8 → 9`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
      hact.2.2.2.1.2 (by omega)
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc9 hvended (by omega), termRem_pc8 hendP hpc, hvreg3,
          Nat.add_comm (59 - 6 * ((lastState u0 h0).ctl 0).reg 3) 1,
          ← Nat.add_sub_assoc (show 6 * ((lastState u0 h0).ctl 0).reg 3 ≤ 59 from
            le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)) 1]
        exact Nat.le_refl _
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- branch `9 → 10` or `13`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
      hact.2.2.2.1.2 (by omega)
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, hv13⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc10 hvended (by omega), termRem_pc9 hendP hpc, hvreg3,
          Nat.add_comm (58 - 6 * ((lastState u0 h0).ctl 0).reg 3) 1,
          ← Nat.add_sub_assoc (show 6 * ((lastState u0 h0).ctl 0).reg 3 ≤ 58 from
            le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)) 1]
        exact Nat.le_refl _
      · have h6 : 6 * ((lastState u0 h0).ctl 0).reg 3 ≤ 54 :=
          Nat.mul_le_mul le_rfl h3le
        rw [termRem_pc13 hvended hv13, termRem_pc9 hendP hpc]
        calc 1 + 1 ≤ 5 := by omega
          _ ≤ 5 + (54 - 6 * ((lastState u0 h0).ctl 0).reg 3) := Nat.le_add_right _ _
          _ = 59 - 6 * ((lastState u0 h0).ctl 0).reg 3 :=
            (Nat.add_sub_assoc h6 5).symm
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- add `10 → 11`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 + 1 :=
      hact.2.2.2.1.1 hpc
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · have h6 : 6 * ((lastState u0 h0).ctl 0).reg 3 ≤ 54 :=
          Nat.mul_le_mul le_rfl h3le
        rw [termRem_pc11 hvended (by omega), termRem_pc10 hendP hpc, hvreg3]
        calc 3 + 6 * (10 - (((lastState u0 h0).ctl 0).reg 3 + 1)) + 1
            = 4 + 6 * (9 - ((lastState u0 h0).ctl 0).reg 3) := by
              rw [show (10 : Nat) - (((lastState u0 h0).ctl 0).reg 3 + 1) =
                9 - ((lastState u0 h0).ctl 0).reg 3 from by
                rw [show (10 : Nat) = Nat.succ 9 from rfl,
                  show ((lastState u0 h0).ctl 0).reg 3 + 1 =
                    Nat.succ ((lastState u0 h0).ctl 0).reg 3 from rfl,
                  Nat.succ_sub_succ_eq_sub],
                Nat.add_comm (3 + 6 * (9 - ((lastState u0 h0).ctl 0).reg 3)) 1,
                ← Nat.add_assoc]
          _ = 4 + (54 - 6 * ((lastState u0 h0).ctl 0).reg 3) :=
            congrArg (fun x => 4 + x) (Nat.mul_sub_left_distrib 6 9 _)
          _ = 58 - 6 * ((lastState u0 h0).ctl 0).reg 3 :=
            (Nat.add_sub_assoc h6 4).symm
          _ ≤ 58 - 6 * ((lastState u0 h0).ctl 0).reg 3 := Nat.le_refl _
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- sub `11 → 12`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
      hact.2.2.2.1.2 (by omega)
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, -⟩
      · rw [termRem_pc12 hvended (by omega), termRem_pc11 hendP hpc, hvreg3]
        exact Nat.le_of_eq (by
          rw [Nat.add_comm (2 + 6 * (10 - ((lastState u0 h0).ctl 0).reg 3)) 1,
            ← Nat.add_assoc])
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- branch `12 → 13` or `7`
    have hvended : v.ref.ended 0 = false :=
      (hact.2.2.2.2.2 (by omega)).trans hendP
    have hvreg3 : (v.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
      hact.2.2.2.1.2 (by omega)
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, hv7⟩ | ⟨h13, -⟩
      · rw [termRem_pc13 hvended (by omega), termRem_pc12 hendP hpc]
        exact Nat.le_add_right _ _
      · exact absurd (hpc.symm.trans h9) (by omega)
      · have h6 : 6 * ((lastState u0 h0).ctl 0).reg 3 ≤ 60 :=
          le_trans (Nat.mul_le_mul le_rfl h3le) (by omega)
        rw [termRem_pc7 hvended hv7, termRem_pc12 hendP hpc, hvreg3]
        calc 61 - 6 * ((lastState u0 h0).ctl 0).reg 3 + 1
            = 62 - 6 * ((lastState u0 h0).ctl 0).reg 3 := by
              rw [Nat.add_comm (61 - 6 * ((lastState u0 h0).ctl 0).reg 3) 1,
                ← Nat.add_sub_assoc (le_trans h6 (by omega)) 1]
          _ = 2 + 6 * (10 - ((lastState u0 h0).ctl 0).reg 3) := by
              rw [Nat.mul_sub_left_distrib]
              exact (Nat.add_sub_assoc h6 2).symm
          _ ≤ 2 + 6 * (10 - ((lastState u0 h0).ctl 0).reg 3) := Nat.le_refl _
      · exact absurd (hpc.symm.trans h13) (by omega)
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro hendNew
      rw [hvended] at hendNew
      cases hendNew
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- stop `13`, not ended: the end witness is this step
    have hvendedT : v.ref.ended 0 = true := hact.2.2.2.2.1 hpc
    have hrem : termRem v + 1 ≤ termRem (lastState u0 h0) := by
      rcases hact.2.2.1 with hv | ⟨h9, -, -⟩ | ⟨h12, -, -⟩ | ⟨h13, hv13⟩
      · rw [termRem_ended hvendedT, termRem_pc13 hendP hpc]
      · exact absurd (hpc.symm.trans h9) (by omega)
      · exact absurd (hpc.symm.trans h12) (by omega)
      · rw [termRem_ended hvendedT, termRem_pc13 hendP hpc]
    refine ⟨hclass.1, ?_, ?_, ?_⟩
    · rw [hactsEq]; omega
    · intro _
      cases hstep with
      | act hfin hout hstarted hended hinstr hexec =>
        rw [hpc, term_instr_elab] at hinstr
        simp only [show ¬((13 : Nat) = 3) by omega, show ¬((13 : Nat) = 4) by omega,
          show ¬((13 : Nat) = 5) by omega, show ¬((13 : Nat) = 6) by omega,
          show ¬((13 : Nat) = 7) by omega, show ¬((13 : Nat) = 8) by omega,
          show ¬((13 : Nat) = 9) by omega, show ¬((13 : Nat) = 10) by omega,
          show ¬((13 : Nat) = 11) by omega, show ¬((13 : Nat) = 12) by omega, ↓reduceIte,
          Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, _, _, _, _, rfl⟩
    · intro ch' hmem x y vv' d' cell' w' rd' hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnoPre ch' hmem x y vv' d' cell' w' rd' hcon
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact hpre x y vv' d' cell' w' rd' hcon
  · -- ended at `13`: no acting step
    have hbad := hact.2.1
    rw [hendP] at hbad
    cases hbad

/-- Transport of the segment invariant when the appended choice changes
    neither control nor the ended flag and is not an acting step. -/
theorem termSegInv_transport {u0 : CSys} {h0 : List Choice} {ch : Choice}
    (ih : TermSegInv u0 h0) (hseg0 : beforeHw h0 = h0)
    (hctl : ch.2.ctl = (lastState u0 h0).ctl)
    (hended : ch.2.ref.ended 0 = (lastState u0 h0).ref.ended 0)
    (hInv : TermInv ch.2)
    (hacts : actsCount 0 (h0 ++ [ch]) = actsCount 0 h0)
    (hchform : ∀ x y vv d cell w rd, ch.1 ≠ some (.act x (some (.preempt x y)) vv d cell w rd))
    (happend : beforeHw (h0 ++ [ch]) = h0 ++ [ch]) :
    TermSegInv u0 (h0 ++ [ch]) := by
  obtain ⟨hinv0, hbound, hendMem, hnoPre⟩ := ih
  rw [hseg0] at hinv0 hbound hendMem hnoPre
  have hlast : lastState u0 (h0 ++ [ch]) = ch.2 := by
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.map_some, Option.getD_some]
  have hpcEq : (ch.2.ctl 0).pc = ((lastState u0 h0).ctl 0).pc :=
    congrArg Ctl.pc (congrFun hctl 0)
  have hregEq : (ch.2.ctl 0).reg 3 = ((lastState u0 h0).ctl 0).reg 3 :=
    congrArg (fun l => l.reg 3) (congrFun hctl 0)
  have hremEq : termRem ch.2 = termRem (lastState u0 h0) := by
    unfold termRem
    rw [hended, hpcEq, hregEq]
  simp only [TermSegInv, happend, hlast]
  refine ⟨hInv, ?_, ?_, ?_⟩
  · rw [hacts, hremEq]
    exact hbound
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

end Gabbro.Core.Goal.M1
