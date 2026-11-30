module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers

/-
  Being active fails for the combined rules: the memory allocation guard requires a live context
  but no running scheduling status, while `Ref.activeOnlyAt` demands `running` for every effect.
  A state with a live but suspended context fires an allocation and violates the property. The
  rule is left unchanged; the proposed strengthening is to add the acting context's running
  status (`s.shared.status c = .running`) to every success premise that emits a non-exempt
  reference step — the fence and special-cell premises already carry exactly this.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- An allocation step of context zero. -/
def cxActiveStep : Ref.Step := .alloc 0 10 4 0 .data 0 1

/-- One live but suspended context over empty shared state. -/
def cxActiveState : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := { (Shared.empty (fun c => c)) with status := fun _ => .suspended } }

/-- The successor after the allocation. -/
def cxActiveT : BaseSystem := Memory.applyRefStep cxActiveState cxActiveStep

theorem cxActiveGuard : Memory.memGuard Memory.allocShape Memory.regionProp cxActiveState cxActiveStep := by
  unfold Memory.memGuard Memory.contextAlive Memory.regionProp Memory.stepMemorySafe
    Memory.stepRaceFree
  constructor
  · simp only [cxActiveStep, Ref.Step.ctx, cxActiveState]
    exact ⟨c0, rfl⟩
  constructor
  · simp only [Memory.allocShape, cxActiveStep]
  constructor
  · intro b cell hb hl
    simp only [cxActiveState, cxActiveStep, Ref.Step.apply, BaseSystem.toRef, Shared.empty,
      Ref.State.empty] at hb
    cases hb
  · exact Memory.stepRaceFree_of_events_nil cxActiveState cxActiveStep rfl

/-- The allocation rule fires for the suspended context. -/
theorem cxActiveFires :
    allRules.rule BName.allocRegion cxActiveState (some (.ref cxActiveStep)) cxActiveT := by
  show Memory.memAllocRegionRule cxActiveState (some (.ref cxActiveStep)) cxActiveT
  simp only [Memory.memAllocRegionRule, Memory.memRule]
  exact ⟨cxActiveStep, Or.inl ⟨cxActiveGuard, rfl, rfl⟩⟩

/-- Being active is false over the combined rules: the allocation above has no running status. -/
theorem allRules_activeOnlyAt_false :
    ¬ GroupRulesGuarantee Ref.activeOnlyAt allRules := by
  intro h
  have hf := h BName.allocRegion cxActiveState cxActiveT (some (.ref cxActiveStep)) cxActiveFires
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.activeOnlyAt, Ref.Step.ctx,
    BaseSystem.toRef, cxActiveState, cxActiveStep, Shared.empty] at hf
  exact absurd hf (by decide)

end Gabbro.Core.Base.Impl
