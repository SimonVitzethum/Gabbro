module

public import Core.Ast.LowLevel.Mem.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

private theorem elaborateMem_ne_mapDevice {scope : MemScope} {tree : MemTree form}
    {sp virt : Nat} {endpoint : Endpunkt} {rights : List Speicherdienst} :
    elaborateMem scope tree ≠ some (.mapDevice sp virt endpoint rights) := by
  intro resolved
  cases tree <;> simp only [elaborateMem, Option.map_eq_some_iff, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
    exists_false] at resolved
  case vmNew => split at resolved <;> simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at resolved

private theorem elaborateMemAt_ne_mapDevice {target : ZielDaten} {scope : MemScope}
    {tree : MemTree form} {sp virt : Nat} {endpoint : Endpunkt} {rights : List Speicherdienst} :
    elaborateMemAt target scope tree ≠ some (.mapDevice sp virt endpoint rights) := by
  intro resolved
  cases tree <;> simp only [elaborateMemAt] at resolved
  all_goals first
    | exact elaborateMem_ne_mapDevice resolved
    | split at resolved <;> first | exact elaborateMem_ne_mapDevice resolved | cases resolved

private theorem mapDeviceOrigin_of_source {k : Katalog} {scope : MemScope} {space name : Identifier}
    {sourceVirt virt sp : Nat} {endpoint : Endpunkt} {sourceRights rights : List Speicherdienst}
    (resolved : elaborateMemIn k scope (.mapSpace space sourceVirt name sourceRights .device) =
      some (.mapDevice sp virt endpoint rights)) :
    sourceVirt = virt ∧ sourceRights = rights ∧ scope.slotRaum space = some sp ∧
      scope.deviceEndpoint name = some endpoint ∧ (k.deviceWindow endpoint).isSome = true ∧
      .execute ∉ rights := by
  cases spFound : scope.slotRaum space with
  | none =>
    simp only [elaborateMemIn, spFound, Option.bind_eq_bind, Option.bind_none] at resolved
    cases resolved
  | some slot =>
    cases nameFound : scope.deviceEndpoint name with
    | none =>
      simp only [elaborateMemIn, spFound, nameFound, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none] at resolved
      cases resolved
    | some device =>
      cases windowFound : k.deviceWindow device with
      | none =>
        simp only [elaborateMemIn, spFound, nameFound, windowFound, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none] at resolved
        cases resolved
      | some extent =>
        simp only [elaborateMemIn, spFound, nameFound, windowFound, Option.bind_eq_bind,
          Option.bind_some] at resolved
        split at resolved
        · rename_i noExecute
          obtain ⟨alignedSlot, alignedVirt, alignedDevice, alignedRights⟩ :=
            MemInstruction.mapDevice.inj (Option.some.inj resolved)
          subst sp
          subst endpoint
          subst rights
          exact ⟨alignedVirt, rfl, rfl, rfl, by rw [windowFound]; rfl, noExecute⟩
        · cases resolved

theorem mapDevice_origin : MapDeviceOriginAussage := by
  intro form k scope tree sp virt endpoint rights resolved
  cases tree
  case mapSpace space sourceVirt name sourceRights kind =>
    cases kind
    case device =>
      obtain ⟨rfl, rfl, slot, endpointFound, window, permitted⟩ := mapDeviceOrigin_of_source resolved
      exact ⟨space, name, HEq.rfl, slot, endpointFound, window, permitted⟩
    all_goals
      simp only [elaborateMemIn] at resolved
      exact (elaborateMemAt_ne_mapDevice resolved).elim
  all_goals
    simp only [elaborateMemIn] at resolved
    exact (elaborateMemAt_ne_mapDevice resolved).elim

theorem mapDevice_meaning : MapDeviceMeaningAussage := by
  intro target s c sp virt endpoint rights next evaluation
  obtain ⟨space, k, extent, spaceFound, loader, grant, installed⟩ :=
    MemInstruction.mapDeviceExtent evaluation
  obtain ⟨row, described, selected, mmio, _, aligned, rfl⟩ := Katalog.deviceWindow_grant grant
  simp only [MemFrame.installMapping] at installed
  split at installed
  · rename_i guards
    have permitted := decide_eq_true_eq.mp guards.1
    cases Option.some.inj installed
    let entries : List (Nat × Seiteneintrag) := (List.range ((row.window.bis - row.window.von) / target.seitengranule)).map
        (fun i => (virt / target.seitengranule + i,
          ⟨row.window.von / target.seitengranule + i, rights, space.generation, .device⟩))
    let mapped : Adressraum := { space with entries := space.entries ++ entries }
    refine ⟨k, row, space, mapped, loader, permitted.1, described, selected, mmio, permitted.2,
      permitted.1 ▸ aligned, spaceFound, ?_, rfl, rfl, rfl, rfl⟩
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp spaceFound).1
  · cases installed

private theorem deviceCatalogue_implReach {k : Katalog} {code : List MemInstruction}
    {start : AussenStart} {s : MemState}
    (reached : (memProgram k code).system.ImplErreichbar (I.startzustand (memProgram k code) start).2 s) :
    (s.lokal entryContext).deviceCatalogue = some k := by
  induction reached with
  | start => rfl
  | schritt c _ _ _ step ih =>
    obtain ⟨op, _, frame, _, _, rfl⟩ := step
    rw [(op.interior_loader frame c entryContext _).1]
    exact ih

theorem mapDevice_run : MapDeviceRunAussage := by
  intro k code start hw t s next trace sp virt endpoint rights E reached head step
  obtain ⟨op, frame, chosen, evaluated, _, rfl⟩ := memKontextSchrittGenau step
  cases Option.some.inj (chosen.symm.trans head)
  obtain ⟨catalogue, row, _, _, stamp, _, described, selected, mmio, _, aligned,
    _, _, result, _, _, _⟩ := mapDevice_meaning evaluated
  have same := Option.some.inj (stamp.symm.trans (deviceCatalogue_implReach reached))
  subst catalogue
  exact ⟨row, described, selected, mmio, aligned, by
    simpa only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance,
      Function.update_self] using result⟩

end Gabbro.Core.Ast.LowLevel
