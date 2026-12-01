module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold13

/-
  The obligations of ends of contexts, protects and device phase changes, fixed at the moment of their
  event: no handle held at the end of a context has a live cell, a protect shrinks a held handle, and a
  device phase change goes through a held write handle of a device cell.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound
  optB_sound)

/-- Every handle B gives names a cell with its generation. -/
theorem gives_cell {P : List Ev} {rd : Reader} {k : Book} (hh : HoldInv P rd) (hc : CellInv P rd k)
    {c : Ctx} {h : Handle} {g : Nat} (hgv : (XL P).Gives c h g) :
    ∃ cell, rd.state.cells h.base = some cell ∧ cell.gen = h.gen := by
  rcases hgv with ⟨size, owner, label, kind, purpose, dur, hev, _⟩ | ⟨d, a, hev⟩ | ⟨h0, hev, hb, hgn, _⟩
  · obtain ⟨cell, hcell, _, hg, _⟩ := hc.ofEvent g c h.base size h.gen owner label purpose dur kind hev
    exact ⟨cell, hcell, hg⟩
  · obtain ⟨_, _, a', sz, o, l, kd, pu, du, _, hev'⟩ := hh.uses g _ d h hev (Or.inr ⟨c, a, rfl⟩)
    obtain ⟨cell, hcell, _, hg, _⟩ := hc.ofEvent a' d h.base sz h.gen o l pu du kd hev'
    exact ⟨cell, hcell, hg⟩
  · obtain ⟨_, _, a', sz, o, l, kd, pu, du, _, hev'⟩ := hh.uses g _ c h0 hev (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨cell, hcell, _, hg, _⟩ := hc.ofEvent a' c h0.base sz h0.gen o l pu du kd hev'
    rw [hb] at hcell
    rw [hgn] at hg
    exact ⟨cell, hcell, hg⟩

/-- The obligations fixed at the events of ends of contexts, grants, protects and device phase changes. -/
structure HExt (P : List Ev) : Prop where
  selfGrant : ∀ (i c d : Nat) (h : Handle) (a : Option Nat), P[i]? = some (Ev.grant c d h a) → c = d
  leak : ∀ (i c : Nat), P[i]? = some (Ev.endCtx c) → ∀ h, HH P c h i →
    ∃ f, f < i ∧ (XL P).Ends f h.base h.gen ∧ ∃ e, P[f]? = some e ∧ e.ctx = c
  shrink : ∀ (i c : Nat) (h : Handle) (r : Nat), P[i]? = some (Ev.protect c h r) →
    ∃ h0, HH P c h0 i ∧ h0.base = h.base ∧ h0.gen = h.gen ∧ Nat.land r h0.rights = r
  device : ∀ (i c dev ph : Nat), P[i]? = some (Ev.devicePhase c dev ph) →
    ∃ h, HH P c h i ∧ h.base = dev ∧ h.write = true ∧
      ∃ (a sz o l pu du c' : Nat), P[a]? = some (Ev.alloc c' dev sz h.gen o l .device pu du)

end Gabbro.Core.Bridge
