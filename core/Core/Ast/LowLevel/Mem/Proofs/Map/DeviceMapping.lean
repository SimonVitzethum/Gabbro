module

public import Core.Ast.LowLevel.Mem.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

theorem mapDevice_origin : MapDeviceOriginAussage := by
  intro k scope space virt name rights sp endpoint resolved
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
          obtain ⟨alignedSlot, _, alignedDevice, _⟩ :=
            MemInstruction.mapDevice.inj (Option.some.inj resolved)
          subst sp
          subst endpoint
          exact ⟨rfl, rfl, by rw [windowFound]; rfl, noExecute⟩
        · cases resolved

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
    (reached : (memProgram k code).system.ImplErreichbar (I.start (memProgram k code) start).2 s) :
    (s.lokal entryContext).deviceCatalogue = some k := by
  induction reached with
  | start => rfl
  | schritt c _ _ _ step ih =>
    obtain ⟨_, _, frame, _, _, rfl⟩ := step
    rw [MemFrame.advance_deviceCatalogue]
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
    simpa only [MemFrame.advance, Function.update_self] using result⟩

end Gabbro.Core.Ast.LowLevel
