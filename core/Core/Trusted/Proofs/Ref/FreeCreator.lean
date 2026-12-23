module

public import Core.Trusted.Properties

@[expose] public section

namespace Gabbro.Core.Ref

/-!
  The creator disjunct of the `free` clause of `memorySafeAt`: a free through a usable
  read-only handle is memory-safe when the freeing context created the cell, and not
  memory-safe when it did not. Both directions are realized on one concrete state.
  An erase keeps the write right in both cases (`memorySafeAt .erase` is unchanged).
-/

/-- A free by the cell's creator through a usable handle (with or without the write
    right) satisfies `memorySafeAt`. -/
theorem memorySafeAt_free_of_creator {s : State} {c : Ctx} {via : Cap} {d shp : Nat}
    (hU : Usable s c via) (hc : s.creator via.loc via.gen = c) :
    memorySafeAt s (.free c via d shp) :=
  Or.inl ⟨hU, Or.inr hc⟩

/-- A free through a usable read-only handle by a context that did not create the
    cell does not satisfy `memorySafeAt`. -/
theorem not_memorySafeAt_free_of_noncreator {s : State} {c : Ctx} {via : Cap} {d shp : Nat}
    (hU : Usable s c via) (hw : via.write = false) (hc : s.creator via.loc via.gen ≠ c) :
    ¬ memorySafeAt s (.free c via d shp) := by
  intro h
  rcases h with ⟨-, h2 | h2⟩ | ⟨h2, -⟩
  · rw [hw] at h2
    cases h2
  · exact hc h2
  · rw [hw] at h2
    cases h2

/-- The one live cell of the creator pair, at base `0` with generation `0`. -/
def freeCreatorCell : Cell where
  size := 1
  owner := 0
  gen := 0
  label := 0
  kind := Kind.data
  purpose := 0
  state := CellState.live
  layout := fun _ => some (0, 1)
  exec := false

/-- The read-only handle of the creator pair. -/
def freeCreatorCap : Cap where
  loc := 0
  gen := 0
  write := false

/-- The concrete state of the creator pair: one live cell at `0` (generation `0`),
    held read-only by contexts `1` and `2`, created by context `1`. -/
def freeCreatorState : State :=
  { (State.empty fun _ => 0) with
    cells := upd (fun _ => none) 0 (some freeCreatorCell)
    held := upd (upd (fun _ => []) 1 [freeCreatorCap]) 2 [freeCreatorCap]
    creator := fun _ _ => 1 }

/-- The creator frees its read-only handle memory-safely. -/
theorem freeCreatorState_creator_memorySafeAt :
    memorySafeAt freeCreatorState (.free 1 freeCreatorCap 0 0) := by
  apply memorySafeAt_free_of_creator
  · exact ⟨List.mem_cons_self, freeCreatorCell, rfl, rfl, rfl⟩
  · rfl

/-- The non-creator does not free the same read-only handle memory-safely. -/
theorem freeCreatorState_noncreator_not_memorySafeAt :
    ¬ memorySafeAt freeCreatorState (.free 2 freeCreatorCap 0 0) := by
  apply not_memorySafeAt_free_of_noncreator
  · exact ⟨List.mem_cons_self, freeCreatorCell, rfl, rfl, rfl⟩
  · rfl
  · decide

end Gabbro.Core.Ref
