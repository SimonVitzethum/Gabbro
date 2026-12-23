module

public import Core.Trusted.Runs.CodeOutside
public import Core.Trusted.Proofs.AB.Agree.Life.Reclaim

/-
  A revoked cell gives its addresses back. The free of a revoked cell through its writable handle is memory safe,
  once; after it the same addresses can be allocated again, at the next generation. Under row 21 no device reaches the
  revoked generation any more, before the free and after the new allocation alike; without the row a stale translation
  still answers, and the access through it is outside memory safety whatever became of the addresses.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- After the revoke of a cell through a writable handle its return is open. -/
theorem reclaims_of_revoke {s : State} {c : Ctx} {via : Cap} {shp : Nat}
    (hs : memorySafeAt s (.revoke c via shp)) (hw : via.write = true) :
    Reclaims (Step.apply s (.revoke c via shp)) via := by
  obtain ⟨_, cell, hc, _, hg⟩ := hs
  refine ⟨hw, List.mem_cons_self, { cell with state := .quarantined }, ?_, rfl, hg⟩
  rw [AB.apply_revoke_cells, if_pos rfl, hc]
  rfl

/-- The return of a revoked cell is memory safe, whoever of the program does it. -/
theorem free_of_reclaims {s : State} {via : Cap} (h : Reclaims s via) (c : Ctx) (d shp : Nat) :
    memorySafeAt s (.free c via d shp) := Or.inr h

/-- A revoked cell is returned once: after the free no free of its generation is memory safe. -/
theorem free_once {s : State} {c d : Ctx} {via via' : Cap} {n shp n' shp' : Nat}
    (hs : memorySafeAt s (.free c via n shp)) (hl : via'.loc = via.loc) (hg : via'.gen = via.gen) :
    ¬ memorySafeAt (Step.apply s (.free c via n shp)) (.free d via' n' shp') := fun h => by
  refine AB.not_gone_of_free h ?_
  obtain ⟨cell, hc, hgen⟩ : ∃ cell, s.cells via.loc = some cell ∧ via.gen = cell.gen := by
    rcases hs with ⟨⟨_, cell, hc, _, h⟩, _⟩ | ⟨_, _, cell, hc, _, h⟩ <;> exact ⟨cell, hc, h⟩
  refine ⟨{ cell with state := .freed }, ?_, Nat.le_of_eq (hg.trans hgen), fun _ => rfl⟩
  rw [AB.apply_free_cells, if_pos hl, hc]
  rfl

/-- After the return the addresses serve a new cell: an allocation inside the old extent that starts at its base is
    memory safe where the old cell overlapped no other one, and its generation is the next one. -/
theorem alloc_of_reclaimed {s : State} {via : Cap} {cell : Cell} (h : Reclaims s via)
    (hc : s.cells via.loc = some cell) {size : Nat} (hpos : 0 < size) (hle : size ≤ cell.size)
    (hend : via.loc + cell.size ≤ 2 ^ 64)
    (hdis : ∀ b other, b ≠ via.loc → s.cells b = some other → other.state ≠ .freed →
      b + other.size ≤ via.loc ∨ via.loc + cell.size ≤ b)
    {layout : Nat → Option (Nat × Nat)} (hlay : LayoutOk size layout)
    (hdur : ∀ b n, s.durRegion = some (b, n) → via.loc + size ≤ b ∨ b + n ≤ via.loc ∨ (via.loc = b ∧ size = n))
    (c d : Ctx) (n shp label purpose dur shp' : Nat) :
    memorySafeAt (Step.apply s (.free c via n shp)) (.alloc d via.loc size label .data purpose dur layout false shp') ∧
      ((Step.apply (Step.apply s (.free c via n shp))
        (.alloc d via.loc size label .data purpose dur layout false shp')).cells via.loc).map Cell.gen =
        some (via.gen + 1) := by
  have hown : (Step.apply s (.free c via n shp)).cells via.loc = some { cell with state := .freed } := by
    rw [AB.apply_free_cells, if_pos rfl, hc]
    rfl
  refine ⟨⟨fun b other ho hl => ?_, fun other ho => ?_, fun h => (nomatch h), hpos, Nat.le_trans (Nat.add_le_add_left hle _) hend, hlay, hdur⟩, ?_⟩
  · by_cases hb : b = via.loc
    · subst hb
      rw [hown] at ho
      exact absurd (congrArg Cell.state (Option.some.inj ho)).symm hl
    · rw [AB.apply_free_cells, if_neg hb] at ho
      rcases hdis b other hb ho hl with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_trans (Nat.add_le_add_left hle _) h)
  · rw [hown] at ho
    exact (congrArg Cell.state (Option.some.inj ho)).symm
  · obtain ⟨_, _, cell', hc', _, hg⟩ := h
    rw [hc] at hc'
    cases hc'
    rw [AB.apply_alloc_cells, if_pos rfl, hown, hg]
    rfl

/-- Under row 21 no outside context reaches a revoked generation through a stale translation, in any later state. -/
theorem no_stale_of_revoked {hw : Hw} {s : State} {c : Ctx} {cap : Cap} (h21 : hw.iommuFlushOnRevoke = true)
    (hr : (cap.loc, cap.gen) ∈ s.revoked) : ¬ StaleAllowed hw s c cap := by
  rintro (h | ⟨h, _⟩)
  · rw [h21] at h
    cases h
  · exact h hr

/-- An access through a handle of another generation than the cell now has is outside memory safety: where a stale
    translation or a queued write of the revoked generation remains, the program is refused as before. -/
theorem stale_unsafe {s : State} {c : Ctx} {via : Cap} {ev : Event} {t : Option Msg} {d : Nat} {cell : Cell}
    (hc : s.cells via.loc = some cell) (hg : via.gen ≠ cell.gen ∨ cell.state ≠ .live) :
    ¬ memorySafeAt s (.access c via ev t d) := by
  intro h
  obtain ⟨⟨_, cell', hc', hl, hg'⟩, _⟩ := h
  rw [hc] at hc'
  cases hc'
  rcases hg with h | h
  · exact h hg'
  · exact h hl

end Gabbro.Core.Ref
