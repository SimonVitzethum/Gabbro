module

public import Core.Ast.LowLevel.Mem.Meaning
public import Core.Ast.LowLevel.DeviceAt.DeviceSpace

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

theorem MemInstruction.selectRegion_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {slot aSlot nSlot handler : Nat} {next : MemFrame}
    (evaluated : (MemInstruction.selectRegion slot aSlot nSlot handler).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  cases region : heldMemRegion target s c slot with
  | none =>
      simp only [MemInstruction.evaluate, region, Option.some.injEq] at evaluated
      subst next
      exact ⟨rfl, rfl, rfl⟩
  | some grant =>
      cases ha : (s.lokal c).values aSlot with
      | none =>
          simp only [MemInstruction.evaluate, region, ha] at evaluated
          cases Option.some.inj evaluated
          exact ⟨rfl, rfl, rfl⟩
      | some a =>
          cases hn : (s.lokal c).values nSlot with
          | none =>
              simp only [MemInstruction.evaluate, region, ha, hn] at evaluated
              cases Option.some.inj evaluated
              exact ⟨rfl, rfl, rfl⟩
          | some n =>
              simp only [MemInstruction.evaluate, region, ha, hn] at evaluated
              split at evaluated
              · cases Option.some.inj evaluated
                exact ⟨rfl, rfl, rfl⟩
              · cases Option.some.inj evaluated
                exact ⟨rfl, rfl, rfl⟩

theorem MemInstruction.setValue_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {slot value : Nat} {next : MemFrame}
    (evaluated : (MemInstruction.setValue slot value).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  simp only [MemInstruction.evaluate] at evaluated
  cases Option.some.inj evaluated
  exact ⟨rfl, rfl, rfl⟩

theorem MemInstruction.deviceAt_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {slot aSlot nSlot handler : Nat} {layout : Identifier} {next : MemFrame}
    (evaluated : (MemInstruction.deviceAt slot aSlot nSlot layout handler).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  cases ha : (s.lokal c).values aSlot with
  | none =>
      simp only [MemInstruction.evaluate, ha, Option.some.injEq] at evaluated
      subst next
      exact ⟨rfl, rfl, rfl⟩
  | some a =>
      cases hn : (s.lokal c).values nSlot with
      | none =>
          simp only [MemInstruction.evaluate, ha, hn, Option.some.injEq] at evaluated
          subst next
          exact ⟨rfl, rfl, rfl⟩
      | some n =>
          simp only [MemInstruction.evaluate, ha, hn] at evaluated
          exact evaluateDeviceAt_frame evaluated

end Gabbro.Core.Ast.LowLevel
