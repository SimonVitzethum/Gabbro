module

public import Core.Ast.LowLevel.Iommu.Routing

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def IoMapCut {k : Katalog} {code : List MemInstruction} {unit : IommuDiscovery k}
    (env : Katalog.Umgebung) (run : MemRun k code (iommu := some unit))
    (cut : Nat) (before after : MemState) (spur : SchrittSpur Nat UInt8)
    (domain virt slot : Nat) (rights : List Speicherdienst) : Prop :=
  Laeufe (memProgram k code (iommu := some unit)) env run ∧
  MemStepAt run cut before (.kontext entryContext (), spur) after ∧
  (memProgram k code (iommu := some unit)).system.kopf before entryContext =
    some (.mapIoSpace domain virt slot rights)

/-- The domain table acquires exactly the pages of the live grant, at the
    domain's current generation. The CPU table, cache and byte graph stay fixed. -/
def IoMappingRunAussage : Prop :=
  ∀ {k code} {unit : IommuDiscovery k} env (run : MemRun k code (iommu := some unit))
    cut before after spur domain virt slot rights,
    IoMapCut env run cut before after spur domain virt slot rights →
    let prior := before.lokal entryContext
    let later := after.lokal entryContext
    let z := k.plattform.ziel
    ∃ root region,
      prior.ioSpaces[domain]? = some root ∧
      heldMemRegion z before entryContext slot = some region ∧
      .execute ∉ rights ∧
      (let granule := z.seitengranule
       let entries := (List.range ((region.extent.bis - region.extent.von) / granule)).map fun i =>
         (virt / granule + i, ⟨region.extent.von / granule + i, rights, root.generation, .normal⟩)
       later.ioSpaces = prior.ioSpaces.set domain { root with entries := root.entries ++ entries }) ∧
      later.spaces = prior.spaces ∧ later.tlb = prior.tlb ∧ later.verengt = prior.verengt ∧
      spur = ⟨[], []⟩ ∧ after.graph = before.graph

theorem ioMappingRun : IoMappingRunAussage := by
  intro k code unit env run cut before after spur domain virt slot rights occurrence
  obtain ⟨_, tick, resolved⟩ := occurrence
  obtain ⟨op, frame, head, evaluated, trace, successor⟩ := memKontextSchrittGenau tick.2.2.2
  have same := Option.some.inj (head.symm.trans resolved)
  subst op
  simp only [MemInstruction.evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff] at evaluated
  obtain ⟨_, _, root, table, region, held, installed⟩ := evaluated
  simp only [MemFrame.installMapping] at installed
  split at installed
  · rename_i checked
    simp only [Bool.and_eq_true] at checked
    have right := decide_eq_true_eq.mp checked.1.2
    cases Option.some.inj installed
    subst after
    refine ⟨root, region, table, held, right, ?_, ?_, ?_, ?_, trace, ?_⟩ <;>
      first | rfl | simp only [MemInstruction.successor, MemInstruction.interior,
        MemFrame.advance, Function.update_self]
  · cases installed

/-- A loaded run installs a populated root for an attached requester's PASID.
    The same request failed before the mapping cut. -/
def IoMappingRunJointAussage : Prop :=
  ∃ (k : Katalog) (code : List MemInstruction) (unit : IommuDiscovery k)
    (env : Katalog.Umgebung) (run : MemRun k code (iommu := some unit)) (cut : Nat)
    (before after : MemState) (domain virt slot : Nat) (rights : List Speicherdienst)
    (access : IommuAccess) (physical generation : Nat),
    Annahme.Akzeptiert (memProgram k code (iommu := some unit)) ∧
    IoMapCut env run cut before after ⟨[], []⟩ domain virt slot rights ∧
    access.requester.pasid.isSome = true ∧ unit.paths.requester access.device access.requester ∧
    (before.lokal entryContext).checkIoAccess k.plattform.ziel access = .error .absent ∧
    (after.lokal entryContext).checkIoAccess k.plattform.ziel access = .ok (physical, generation)

def IoMappingRunCoreAussage : Prop :=
  IoMappingRunAussage ∧ IoMappingRunJointAussage

end Gabbro.Core.Ast.LowLevel
