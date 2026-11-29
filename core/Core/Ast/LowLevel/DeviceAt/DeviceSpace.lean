module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

/-- Split `[a, a+n)` from a held device-space region like two consecutive partitions. The selected
    span becomes a device value; the parts before and after stay held in the device-space slots. -/
def MemFrame.deviceSpan (frame : MemFrame) (index slot : Nat) (region : MemRegion) (a n : Nat)
    (layout : Identifier) : MemFrame :=
  let before := { region with extent := ⟨region.extent.von, a⟩ }
  let after := { region with extent := ⟨a + n, region.extent.bis⟩ }
  { frame with
    result := some (.device ⟨⟨a, a + n⟩, layout, none, slot⟩)
    deviceRegions := frame.deviceRegions.set index before ++ [after]
    deviceSlots := frame.deviceSlots ++ [slot] }

/-- Success splits the span; failure forwards to the handler without touching regions. -/
def evaluateDeviceAt (target : ZielDaten) (s : MemState) (c : Kontext)
    (slot a n : Nat) (layout : Identifier) (handler : Nat) : Option MemFrame :=
  match heldDeviceSpaceIndex target s c slot with
  | none => some { (s.lokal c) with result := some (.outside handler) }
  | some (index, region) =>
    if 0 < n ∧ region.extent.von ≤ a ∧ a + n ≤ region.extent.bis then
      some ((s.lokal c).deviceSpan index slot region a n layout)
    else some { (s.lokal c) with result := some (.outside handler) }

theorem evaluateDeviceAt_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {slot a n handler : Nat} {layout : Identifier} {next : MemFrame}
    (evaluated : evaluateDeviceAt target s c slot a n layout handler = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  cases found : heldDeviceSpaceIndex target s c slot with
  | none =>
      simp only [evaluateDeviceAt, found, Option.some.injEq] at evaluated
      subst next
      exact ⟨rfl, rfl, rfl⟩
  | some pair =>
      simp only [evaluateDeviceAt, found] at evaluated
      split at evaluated
      · cases Option.some.inj evaluated
        exact ⟨rfl, rfl, rfl⟩
      · cases Option.some.inj evaluated
        exact ⟨rfl, rfl, rfl⟩

/-- Premise bundle supplied by the arrival contract: a device-space region is handed as class
    `device`, disjoint from every held RAM region and from the image. It is a premise, never a clause
    the checker proves about an arbitrary state; a satisfiable instance establishes that the premises
    hold together. -/
def DeviceSpaceClean (imageBytes : Nat → Option UInt8) (target : ZielDaten) (s : MemState)
    (c : Kontext) : Prop :=
  ∀ slot region, heldDeviceSpace target s c slot = some region →
    (∀ other r, heldMemRegion target s c other = some r →
       other ∉ (s.lokal c).deviceSlots → region.extent.getrennt r.extent) ∧
    (∀ a byte, imageBytes a = some byte → ¬ region.extent.drin a)

def DeviceSpaceDisjointAussage : Prop :=
  ∀ (imageBytes : Nat → Option UInt8) (target : ZielDaten) (s : MemState) (c : Kontext)
    slot region,
    DeviceSpaceClean imageBytes target s c → heldDeviceSpace target s c slot = some region →
      (∀ other r, heldMemRegion target s c other = some r →
         other ∉ (s.lokal c).deviceSlots → region.extent.getrennt r.extent) ∧
      (∀ a byte, imageBytes a = some byte → ¬ region.extent.drin a)

theorem deviceSpace_disjoint_ram : DeviceSpaceDisjointAussage := by
  intro imageBytes target s c slot region clean held
  exact clean slot region held

end Gabbro.Core.Ast.LowLevel
