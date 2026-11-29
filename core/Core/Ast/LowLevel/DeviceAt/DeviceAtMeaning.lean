module

public import Core.Ast.LowLevel.DeviceAt.DeviceSpace
public import Core.Ast.LowLevel.Mem.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- A successful split keeps the parts before and after as held device-space regions and hands the
    middle span out as one linear device value. -/
def DeviceAtPost (before after : MemFrame) (index slot : Nat) (region : MemRegion)
    (a n : Nat) (layout : Identifier)
    (inside : 0 < n ∧ region.extent.von ≤ a ∧ a + n ≤ region.extent.bis) : Prop :=
  ∃ pre post : MemRegion,
    before.deviceRegions[index]? = some region ∧
    pre.extent = ⟨region.extent.von, a⟩ ∧
    post.extent = ⟨a + n, region.extent.bis⟩ ∧
    pre.backing = region.backing ∧ post.backing = region.backing ∧
    after.deviceRegions = before.deviceRegions.set index pre ++ [post] ∧
    (∀ addr, region.extent.drin addr ↔
      pre.extent.drin addr ∨ (a ≤ addr ∧ addr < a + n) ∨ post.extent.drin addr)

def DeviceAtMeaningAussage : Prop :=
  ∀ (target : ZielDaten) (s : MemState) (c : Kontext) slot aSlot nSlot
    (layout : Identifier) handler,
    let op := MemInstruction.deviceAt slot aSlot nSlot layout handler
    (heldDeviceSpaceIndex target s c slot = none →
      op.evaluate target s c =
        some { (s.lokal c) with result := some (.outside handler) }) ∧
    ∀ index region, heldDeviceSpaceIndex target s c slot = some (index, region) →
      match (s.lokal c).values aSlot, (s.lokal c).values nSlot with
      | some a, some n =>
        ((inside : 0 < n ∧ region.extent.von ≤ a ∧ a + n ≤ region.extent.bis) →
          ∃ next device, op.evaluate target s c = some next ∧
            next.result = some (.device device) ∧
            device.window = ⟨a, a + n⟩ ∧ device.layout = layout ∧
            device.identity = none ∧ device.source = slot ∧
            region.extent.enthaelt device.window ∧
            DeviceAtPost (s.lokal c) next index slot region a n layout inside) ∧
        (¬ (0 < n ∧ region.extent.von ≤ a ∧ a + n ≤ region.extent.bis) →
          op.evaluate target s c =
            some { (s.lokal c) with result := some (.outside handler) })
      | _, _ =>
        op.evaluate target s c =
          some { (s.lokal c) with result := some (.outside handler) }

private theorem deviceAt_post (frame : MemFrame) (index slot : Nat) (region : MemRegion)
    (a n : Nat) (layout : Identifier) (atIndex : frame.deviceRegions[index]? = some region)
    (inside : 0 < n ∧ region.extent.von ≤ a ∧ a + n ≤ region.extent.bis) :
    DeviceAtPost frame (frame.deviceSpan index slot region a n layout) index slot region a n
      layout inside := by
  let pre : MemRegion := { region with extent := ⟨region.extent.von, a⟩ }
  let post : MemRegion := { region with extent := ⟨a + n, region.extent.bis⟩ }
  refine ⟨pre, post, atIndex, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rfl
  intro addr
  change (region.extent.von ≤ addr ∧ addr < region.extent.bis) ↔
    (region.extent.von ≤ addr ∧ addr < a) ∨ (a ≤ addr ∧ addr < a + n) ∨
      (a + n ≤ addr ∧ addr < region.extent.bis)
  omega

theorem deviceAt_meaning : DeviceAtMeaningAussage := by
  intro target s c slot aSlot nSlot layout handler
  dsimp only
  constructor
  · intro missing
    cases ha : (s.lokal c).values aSlot with
    | none =>
        simp only [MemInstruction.evaluate, ha]
    | some a =>
        cases hn : (s.lokal c).values nSlot with
        | none =>
            simp only [MemInstruction.evaluate, ha, hn]
        | some n =>
            simp only [MemInstruction.evaluate, ha, hn, evaluateDeviceAt, missing]
  · intro index region held
    have atIndex : (s.lokal c).deviceRegions[index]? = some region := by
      cases hslots : (s.lokal c).deviceSlots.idxOf? slot with
      | none =>
          simp only [heldDeviceSpaceIndex, hslots] at held
          cases held
      | some idx =>
          cases hregs : (s.lokal c).deviceRegions[idx]? with
          | none =>
              simp only [heldDeviceSpaceIndex, hslots, hregs] at held
              cases held
          | some reg =>
              by_cases hunres : (s.lokal c).unreserved target.seitengranule reg.extent
              · simp only [heldDeviceSpaceIndex, hslots, hregs, if_pos hunres,
                  Option.some.injEq] at held
                have hindex : idx = index := congrArg Prod.fst held
                have hregion : reg = region := congrArg Prod.snd held
                subst index
                subst region
                exact hregs
              · simp only [heldDeviceSpaceIndex, hslots, hregs, if_neg hunres] at held
                cases held
    cases ha : (s.lokal c).values aSlot with
    | none =>
        simp only [MemInstruction.evaluate, ha]
    | some a =>
        cases hn : (s.lokal c).values nSlot with
        | none =>
            simp only [MemInstruction.evaluate, ha, hn]
        | some n =>
            simp only [MemInstruction.evaluate, ha, hn]
            constructor
            · intro inside
              let next := (s.lokal c).deviceSpan index slot region a n layout
              let device : MemDevice := ⟨⟨a, a + n⟩, layout, none, slot⟩
              refine ⟨next, device, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
              · change evaluateDeviceAt target s c slot a n layout handler = some next
                simp only [evaluateDeviceAt, held, if_pos inside]
                rfl
              · rfl
              · change region.extent.von ≤ a ∧ a < a + n ∧ a + n ≤ region.extent.bis
                exact ⟨inside.2.1, by omega, inside.2.2⟩
              · exact deviceAt_post (s.lokal c) index slot region a n layout atIndex inside
            · intro outside
              change evaluateDeviceAt target s c slot a n layout handler =
                some { (s.lokal c) with result := some (.outside handler) }
              simp only [evaluateDeviceAt, held, if_neg outside]

/-- A device window never overlaps a held RAM region or the image when the arrival contract's
    device space is clean. -/
def DeviceAtNoRamOverlapAussage : Prop :=
  ∀ (imageBytes : Nat → Option UInt8) (target : ZielDaten) (s : MemState) (c : Kontext)
    slot a n (layout : Identifier) handler next device,
    DeviceSpaceClean imageBytes target s c →
    evaluateDeviceAt target s c slot a n layout handler = some next →
    next.result = some (.device device) →
      (∃ space, heldDeviceSpace target s c slot = some space ∧
        space.extent.enthaelt device.window) ∧
      (∀ other r, heldMemRegion target s c other = some r →
        other ∉ (s.lokal c).deviceSlots → device.window.getrennt r.extent) ∧
      (∀ addr byte, imageBytes addr = some byte → ¬ device.window.drin addr)

private theorem getrennt_of_enthaelt_left {outer inner other : Strecke}
    (contained : outer.enthaelt inner) (separate : outer.getrennt other) :
    inner.getrennt other := by
  rcases contained with ⟨leftBound, nonempty, rightBound⟩
  rcases separate with after | before
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem deviceAt_success {target : ZielDaten} {s : MemState} {c : Kontext}
    {slot a n handler : Nat} {layout : Identifier} {next : MemFrame} {device : MemDevice}
    (evaluated : evaluateDeviceAt target s c slot a n layout handler = some next)
    (result : next.result = some (.device device)) :
    ∃ region, heldDeviceSpace target s c slot = some region ∧
      region.extent.enthaelt device.window ∧ device.window = ⟨a, a + n⟩ := by
  cases found : heldDeviceSpaceIndex target s c slot with
  | none =>
      simp only [evaluateDeviceAt, found, Option.some.injEq] at evaluated
      subst next
      cases result
  | some pair =>
      rcases pair with ⟨index, region⟩
      simp only [evaluateDeviceAt, found] at evaluated
      split at evaluated
      · rename_i inside
        cases Option.some.inj evaluated
        simp only [MemFrame.deviceSpan] at result
        have eqdev := Option.some.inj result
        cases eqdev
        refine ⟨region, ?_, ?_, rfl⟩
        · rw [heldDeviceSpace, found]
          rfl
        · change region.extent.von ≤ a ∧ a < a + n ∧ a + n ≤ region.extent.bis
          exact ⟨inside.2.1, by omega, inside.2.2⟩
      · cases Option.some.inj evaluated
        change some (MemResult.outside handler) = some (MemResult.device device) at result
        cases result

theorem deviceAt_no_ram_overlap : DeviceAtNoRamOverlapAussage := by
  intro imageBytes target s c slot a n layout handler next device clean evaluated result
  obtain ⟨region, space, contained, window⟩ := deviceAt_success evaluated result
  obtain ⟨ramDisjoint, imageClear⟩ := clean slot region space
  refine ⟨⟨region, space, contained⟩, ?_, ?_⟩
  · intro other r held otherSlot
    exact getrennt_of_enthaelt_left contained (ramDisjoint other r held otherSlot)
  · intro addr byte imageByte
    intro inWindow
    apply imageClear addr byte imageByte
    exact ⟨le_trans contained.1 inWindow.1, lt_of_lt_of_le inWindow.2 contained.2.2⟩

end Gabbro.Core.Ast.LowLevel
