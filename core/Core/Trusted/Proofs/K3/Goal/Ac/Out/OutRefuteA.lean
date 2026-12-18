module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutInvA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Why the memory-safety leg is false at `p_out` (BEFUND, k3acan r4): the program
  store at address `14` executes with event width `0` against a cell whose layout
  is `rawLayout`, which declares width `1` at offset `0`; and an outside access
  step carries an event whose `ty`/`width` the outside-step premise does not
  constrain at all. Both violate `memorySafeAt`, so no `AGuaranteesFrom` conjunct
  for `p_out` can hold. The theorems below are the two counterexamples at the
  state level, in the exact form the invariant states are in.
-/

/-- The layout component of memory safety at an access whose location is the
    handle's own base: the cell at the base must declare the event's
    `(ty, width)` pair at offset `0`. -/
theorem layout_eq_of_memorySafeAt_base {s : State} {c : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} {cell : Cell} (hcells : s.cells via.loc = some cell)
    (hloc : ev.loc = via.loc)
    (h : memorySafeAt s (.access c via ev a d)) :
    cell.layout 0 = some (ev.ty, ev.width) := by
  obtain ⟨-, -, cell', hcells', -, -, -, hlayout, -, -⟩ := h
  rw [hloc] at hlayout
  simp only [Nat.sub_self] at hlayout
  rw [hcells] at hcells'
  cases hcells'
  exact hlayout

/-- Counterexample 1: the program store of `p_out` at address `14` is not memory
    safe in a state whose cell at the handle base has layout `rawLayout
    hw.pageWords` — the store event carries width `0`, the layout declares
    `(0, 1)` at offset `0`. -/
theorem out_store_not_memorySafeAt {hw : Hw} (hpw : hw.pageWords ≠ 0)
    {s : State} {b g d : Nat} {cell : Cell}
    (hcells : s.cells b = some cell) (hlayout : cell.layout = rawLayout hw.pageWords) :
    ¬ memorySafeAt s (.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 0, 0, 0⟩ none d) := by
  intro h
  have h0 := layout_eq_of_memorySafeAt_base (s := s) (c := 0)
    (via := ⟨b, g, true⟩) (ev := ⟨0, .write, b, .sc, 7, none, 0, 0, 0⟩)
    (a := none) (d := d) (cell := cell) hcells rfl h
  rw [hlayout] at h0
  simp only [rawLayout, Nat.pos_of_ne_zero hpw, ↓reduceIte] at h0
  cases Option.some.inj h0

/-- Counterexample 2: an outside access whose event declares a `(ty, width)`
    pair other than `(0, 1)` at the handle base is not memory safe in a state
    whose cell there has layout `rawLayout cell.size`. The outside-step premise
    (`OutsideStep`, tier 1) constrains the access location onto the cell's pages
    but not the event's type or width, so both counterexamples occur in accepted
    `p_out` runs. -/
theorem out_env_access_not_memorySafeAt {s : State} {c : Ctx} {cap : Cap} {ev : Event}
    {cell : Cell} {d : Nat}
    (hcells : s.cells cap.loc = some cell) (hlayout : cell.layout = rawLayout cell.size)
    (hsize : 0 < cell.size) (hloc : ev.loc = cap.loc)
    (hbad : (ev.ty, ev.width) ≠ (0, 1)) :
    ¬ memorySafeAt s (.access c cap ev none d) := by
  intro h
  have h0 := layout_eq_of_memorySafeAt_base (s := s) (c := c)
    (via := cap) (ev := ev) (a := none) (d := d) (cell := cell) hcells hloc h
  rw [hlayout] at h0
  simp only [rawLayout, hsize, ↓reduceIte] at h0
  exact hbad (Option.some.inj h0.symm)

/-- In every invariant state of `p_out` at address `14` (not ended), the store
    step the program executes there violates memory safety: the phase clause
    hands over exactly the program cell and handle of counterexample 1. -/
theorem out_pc14_store_not_memorySafeAt {hw : Hw} (hpw : hw.pageWords ≠ 0)
    {u : CSys} (hu : InvOutFree hw u) (hended : u.ref.ended 0 = false)
    (hpc : (u.ctl 0).pc = 14) :
    ∃ b g, ∀ d, ¬ memorySafeAt u.ref
      (.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 0, 0, 0⟩ none d) := by
  obtain ⟨-, -, -, -, -, -, -, -, hphase⟩ := hu
  obtain ⟨b, g, -, -, hprog, -⟩ := (hphase hended).2.2.1 (Or.inr (Or.inr (Or.inl hpc)))
  obtain ⟨cell, hcells, -, -, -, -, -, hlayout, -, -, -, -, -⟩ := hprog
  exact ⟨b, g, fun d => out_store_not_memorySafeAt hpw hcells hlayout⟩

end Gabbro.Core.Goal.M1.Ac
