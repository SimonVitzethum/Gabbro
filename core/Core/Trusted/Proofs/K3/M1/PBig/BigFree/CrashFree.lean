module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.InvFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Preservation by a crash: every context restarts at its entry (program counter `3`
    for `p_big`), every cell is freed, and the invariant at `3` is re-established. -/
theorem inv_crashFree {u : CSys}
    (hu : PBigInvFree u) (hentry : ∀ c, (Ctl.init (elaborateText p_big) c).pc = pBigBase) :
    PBigInvFree ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_big), u.uarch,
      u.timeline⟩ := by
  have hcells : ∀ b, (Step.apply u.ref .crash).cells b =
      (u.ref.cells b).map fun cell => { cell with state := .freed } := fun b => rfl
  have hfreed : ∀ b cell, (Step.apply u.ref .crash).cells b = some cell →
      ∃ c0, u.ref.cells b = some c0 ∧ cell = { c0 with state := .freed } := by
    intro b cell hb
    rw [hcells] at hb
    cases hcv : u.ref.cells b with
    | none =>
      rw [hcv] at hb
      cases hb
    | some c0 =>
      rw [hcv] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact ⟨c0, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hu.startDom, ?_, ?_, ?_, hu.durRegion, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c'
    rfl
  · refine ⟨fun c _ => rfl, fun _ => rfl, ?_⟩
    intro h
    cases h
  · refine ⟨?_, ?_, ?_⟩
    · rw [hentry 0]
    · rw [hentry 0]
      omega
    · intro c' _
      exact hentry c'
  · intro c'
    show (Step.apply u.ref .crash).dom c' =
      if c' = 0 then (if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 141 then 0
        else if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 142 then 1 else 0) else 0
    show u.ref.startDom c' =
      if c' = 0 then (if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 141 then 0
        else if (Ctl.init (elaborateText p_big) 0).pc ≤ pBigBase + 142 then 1 else 0) else 0
    rw [hentry 0, hu.startDom c']
    by_cases hc' : c' = 0
    · subst hc'
      simp only [show (pBigBase ≤ pBigBase + 141) by omega, ↓reduceIte]
    · simp only [hc', ↓reduceIte]
  · intro b cell hb
    obtain ⟨c0, hc0, rfl⟩ := hfreed b cell hb
    exact hu.cells b c0 hc0
  · intro b b' cell cell' hb hb' hne hst _
    obtain ⟨c0, -, rfl⟩ := hfreed b cell hb
    exact (hst rfl).elim
  · refine ⟨[], List.nodup_nil, ?_, Nat.zero_le _, ?_⟩
    · intro p hp
      cases hp
    · intro b cell hb hst
      obtain ⟨c0, -, rfl⟩ := hfreed b cell hb
      exact (hst rfl).elim
  · intro c' r
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro e he
    cases he
  · refine ⟨?_, ?_⟩
    · intro c' r _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · intro _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro _
      rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_⟩
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
  · intro h
    rw [hentry 0] at h
    exact absurd h (by omega)
  · intro _
    show (Step.apply u.ref .crash).askedBy.count (0, 0) = 0
    exact List.count_nil
  · intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.noncesWeak x hx
    refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
    rw [hcells, hc0]
    rfl
  · intro x hx cell hcell
    obtain ⟨c0, -, rfl⟩ := hfreed x.1.1 cell hcell
    exact Or.inr (Or.inl (fun h => by cases h))
  · intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysUsedWeak x hx
    refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
    rw [hcells, hc0]
    rfl
  · intro x hx cell hcell
    obtain ⟨c0, -, rfl⟩ := hfreed x.1 cell hcell
    exact Or.inr (Or.inl (fun h => by cases h))
  · intro x hx
    obtain ⟨c0, hc0, hgen⟩ := hu.keysOnceWeak x hx
    refine ⟨{ c0 with state := .freed }, ?_, hgen⟩
    rw [hcells, hc0]
    rfl
  · intro x hx cell hcell
    obtain ⟨c0, -, rfl⟩ := hfreed x.1 cell hcell
    exact Or.inr (Or.inl (fun h => by cases h))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      rfl
    · intro _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro _
      rfl
    · intro h
      rw [hentry 0] at h
      exact absurd h (by omega)
    · intro _
      rfl
  · intro p hp
    cases hp
  · intro m hm
    cases hm
  · unfold PBigFailAt
    rw [hentry 0]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h.1 (by omega),
      fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · exact hu.shapeLab

  · rfl
  · intro b cell hb
    obtain ⟨c0, hc0, rfl⟩ := hfreed b cell hb
    exact hu.creator0 b c0 hc0

end Gabbro.Core.Goal.M1
