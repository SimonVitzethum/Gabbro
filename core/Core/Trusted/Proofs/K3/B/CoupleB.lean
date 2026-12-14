module

public import Core.Trusted.Proofs.K3.B.TransientB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Coupling of thread derivations at `p0` (assignment K3-B4): two derivations starting from
  phase-related strengthened-invariant controls, whose event lists agree below `N`, can be
  advanced together to the first event at or after `N`, staying phase-related throughout. The
  only slack is the silent jump, which has no event: a derivation may take it before an answer
  while the other takes it after, so phases `1` and `4` are related.
-/

/-- The phase of a control owing an unticked instruction: the send's at `1`, the jump's at `0`. -/
theorem bPhase_tick_pre {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    (bPhase t = 2 ∧ t.pc = 1) ∨ (bPhase t = 4 ∧ t.pc = 0) := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'

/-- The phase of a control owing a ticked instruction: the send's at `1`, the jump's at `0`. -/
theorem bPhase_touch_pre {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    (bPhase t = 3 ∧ t.pc = 1) ∨ (bPhase t = 5 ∧ t.pc = 0) := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr ⟨hph, hpc⟩

/-- The phase of a control owing nothing: the send's next address `0`, the jump's next `1`. -/
theorem bPhase_none_pre {hw : Hw} {t : TCtl} (ht : BInvD hw t) (h0 : t.owed = none) :
    (bPhase t = 0 ∧ t.pc = 0) ∨ (bPhase t = 1 ∧ t.pc = 1) := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.1, h.2.1⟩
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'

/-- Closing branches that join at a point keeps the strengthened invariant. -/
theorem bInvD_atJoin {hw : Hw} {t : TCtl} (ht : BInvD hw t) (j : Nat → Option Nat) :
    BInvD hw (t.atJoin j) :=
  ⟨bInv_atJoin ht.1 j, ht.2⟩

/-- Every index of a pairwise-increasing list starting at or after `N` is at least `N`. -/
theorem mem_ge_cons {N i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hi : N ≤ i) (hpair : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ p ∈ (i, e) :: evs, N ≤ p.1 := by
  rw [List.pairwise_cons] at hpair
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hi
  · have hlt : i < p.1 := hpair.1 p hp
    omega

/-- Agreement below `N` transfers the lower bound on remaining indices to the other list. -/
theorem mem_ge_trans {N : Nat} {evs evs' : List (Nat × Ev)}
    (h1 : ∀ p ∈ evs, N ≤ p.1) (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ evs) :
    ∀ p ∈ evs', N ≤ p.1 := by
  intro p hp
  by_contra hlt
  have hlt' : p.1 < N := by omega
  have hge := h1 p (hmem2 p hp hlt')
  omega

/-- An element of a consumed list at or after `N` lies in its tail, since the head is below `N`. -/
theorem mem_tail_of_cons_ge {N i : Nat} {e : Ev} {evs : List (Nat × Ev)} {p : Nat × Ev}
    (hp : p ∈ (i, e) :: evs) (hge : N ≤ p.1) (hi : i < N) : p ∈ evs := by
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact False.elim (by omega)
  · exact hp

end Gabbro.Core.Goal
