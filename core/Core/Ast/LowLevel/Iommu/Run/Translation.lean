module

public import Core.Ast.LowLevel.Iommu.Run.RouteReach

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Every translated byte names the attached domain and the entry that permits its right. -/
def IoTranslationProvenanceAussage : Prop :=
  ∀ (frame : MemFrame) (z : ZielDaten) (access : IommuAccess) (translation : IoTranslation),
    frame.translateIoAccess z access = .ok translation →
    frame.ioRoute access.requester = some translation.binding ∧
    access.device ∈ translation.binding.group.devices ∧
    ∃ root, frame.ioSpaces[translation.binding.domain]? = some root ∧
      root.abbildung (access.address / z.seitengranule) = some translation.entry ∧
      translation.physical = translation.entry.frame * z.seitengranule +
        access.address % z.seitengranule ∧
      translation.physical < 2 ^ z.physicalBits ∧ access.right ≠ .execute ∧
      access.right ∈ translation.entry.rights

theorem ioTranslationProvenance : IoTranslationProvenanceAussage := by
  intro frame z access translation walked
  cases route : frame.ioRoute access.requester with
  | none =>
    simp only [MemFrame.translateIoAccess, translateIoByte, route] at walked
    cases walked
  | some binding =>
    by_cases denied : access.device ∉ binding.group.devices
    · simp only [MemFrame.translateIoAccess, translateIoByte, route, if_pos denied] at walked
      cases walked
    · have member : access.device ∈ binding.group.devices := Classical.byContradiction denied
      cases table : frame.ioSpaces[binding.domain]? with
      | none =>
        simp only [MemFrame.translateIoAccess, translateIoByte, route, if_neg denied, table, Option.map_none] at walked
        cases walked
      | some root =>
        cases lookup : root.abbildung (access.address / z.seitengranule) with
        | none =>
          simp only [MemFrame.translateIoAccess, translateIoByte, route, if_neg denied, table, Option.map_some, lookup] at walked
          cases walked
        | some entry =>
          simp only [MemFrame.translateIoAccess, translateIoByte, route, if_neg denied, table, Option.map_some, lookup] at walked
          split at walked
          · cases walked
          · rename_i address
            split at walked
            · cases walked
            · rename_i rights
              cases walked
              refine ⟨?_, member, root, ?_, ?_, rfl, Nat.lt_of_not_ge address,
                fun execute => rights (Or.inl execute),
                Classical.byContradiction fun denied => rights (Or.inr denied)⟩
              · first | exact route | rfl
              · first | exact table | rfl
              · first | exact lookup | rfl

/-- The table walk reports absence before the reached mapping and identifies its authorizing
    entry at the very next cut for the same PASID and right. -/
def IoTranslationProvenanceJointAussage : Prop :=
  ∃ (k : Katalog) (code : List MemInstruction) (unit : IommuDiscovery k)
    (env : Katalog.Umgebung) (run : MemRun k code (iommu := some unit)) (cut : Nat)
    (before after : MemState) (domain virt slot : Nat) (rights : List Speicherdienst)
    (access : IommuAccess) (translation : IoTranslation),
    Annahme.Akzeptiert (memProgram k code (iommu := some unit)) ∧
    IoMapCut env run cut before after ⟨[], []⟩ domain virt slot rights ∧
    access.requester.pasid.isSome = true ∧ unit.paths.requester access.device access.requester ∧
    (before.lokal entryContext).translateIoAccess k.plattform.ziel access = .error .absent ∧
    (after.lokal entryContext).translateIoAccess k.plattform.ziel access = .ok translation ∧
    (after.lokal entryContext).ioRoute access.requester = some translation.binding ∧
    access.right ∈ translation.entry.rights

theorem ioTranslationProvenance_erfuellbar : IoTranslationProvenanceJointAussage := by
  obtain ⟨k, code, unit, env, run, cut, before, after, domain, virt, slot, rights, access,
    _, _, accepted, mapCut, pasid, path, denied, checked⟩ := IommuRouteReach.ioMappingRun_erfuellbar
  have prior : (before.lokal entryContext).translateIoAccess k.plattform.ziel access = .error .absent := by
    cases result : (before.lokal entryContext).translateIoAccess k.plattform.ziel access with
    | error reason =>
      simp only [MemFrame.checkIoAccess, result, Except.map] at denied
      cases denied
      rfl
    | ok value =>
      simp only [MemFrame.checkIoAccess, result, Except.map] at denied
      cases denied
  cases result : (after.lokal entryContext).translateIoAccess k.plattform.ziel access with
  | error reason =>
    simp only [MemFrame.checkIoAccess, result, Except.map] at checked
    cases checked
  | ok translation =>
    obtain ⟨route, _, _, _, _, _, _, _, allowed⟩ := ioTranslationProvenance _ _ _ _ result
    exact ⟨k, code, unit, env, run, cut, before, after, domain, virt, slot, rights, access,
      translation, accepted, mapCut, pasid, path, prior, result, route, allowed⟩

end Gabbro.Core.Ast.LowLevel
