module

public import Core.Sicherheit.Base.Impl.System.Group.AllRules
public import Core.Sicherheit.Base.Impl.System.Safety

/-
  The device-access rules do not constrain the kind of the cell at the device location. A usable
  handle to a cell of key kind therefore fires a device read whose reference access violates
  cryptographic hygiene. This is a counterexample to the unqualified crypto guarantee of the
  combined record, not a weakening of any pinned statement.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

private def gapCell : Ref.Cell :=
  { size := 1, owner := 0, gen := 0, label := 1, kind := .key, purpose := 7, state := .live }

private def gapCap : Ref.Cap := { loc := 0, gen := 0, write := true }

private def gapSys : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := { Shared.empty (fun c => c) with
      cells := fun b => if b = 0 then some gapCell else none
      held := fun c => if c = 0 then [gapCap] else [] } }

private def gapStep : Ref.Step :=
  Ref.Step.access 0 gapCap (Ref.Event.mk 0 .read 0 .sc 0 none) none 0

private theorem gapUsable : Ref.Usable gapSys.toRef 0 gapCap := by
  refine ⟨?_, ?_⟩
  · simp only [gapSys, BaseSystem.toRef, List.mem_singleton]
  · refine ⟨gapCell, ?_, rfl, rfl⟩
    simp only [gapSys, BaseSystem.toRef, if_pos]

private theorem gapReadOk : deviceReadOk gapSys 0 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    rcases h with ⟨ev, hmem, _⟩
    change ev ∈ ([] : List Ref.Event) at hmem
    cases hmem
  · exact ⟨gapCap, rfl, gapUsable, gapCell, by simp only [gapSys, if_pos], by decide⟩

private theorem gapFire0 :
    deviceReadRule gapSys (some (.ref gapStep)) (gapSys.applyStep gapStep) := by
  change ∃ c, deviceReadRuleAt c gapSys (some (.ref gapStep)) (gapSys.applyStep gapStep)
  refine ⟨0, Or.inl ⟨0, gapCap, gapReadOk, rfl, gapUsable, ?_, rfl⟩⟩
  rfl

private theorem gapFire :
    allRules.rule BName.deviceRead gapSys (some (.ref gapStep)) (gapSys.applyStep gapStep) := by
  simpa only [allRules, Group.bExternalPart3Rules, Group.externalRules, externalRules,
    concurrencyRules, Memory.memoryRules, securityRules, GroupRules.rule] using gapFire0

/-- The unqualified cryptographic-hygiene guarantee of the combined rule record is false: a device
    read through a live handle to a key cell fires and emits an access that the pinned property
    refuses. -/
theorem allRules_cryptoGuarantee_false : ¬ GroupRulesGuarantee Ref.cryptoHygienicAt allRules := by
  intro hguar
  have hbad := hguar BName.deviceRead gapSys (gapSys.applyStep gapStep) (some (.ref gapStep)) gapFire
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.cryptoHygienicAt, gapStep,
    gapSys, BaseSystem.toRef, gapCap, gapCell, if_pos, reduceCtorEq] at hbad

end Gabbro.Core.Base.Impl
