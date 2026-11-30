module

public import Core.Ast.LowLevel.Mem.Enter.CopyFacts
public import Core.Ast.LowLevel.Mem.Enter.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

def GuestCopyElaboriertAussage : Prop :=
  ∀ {scope tree copy}, elaborateGuest scope tree = some (.copyVm copy) →
    ∃ vm buffer fault binding,
      tree = .copyVm copy.direction vm copy.guestAddress copy.count buffer fault ∧
      scope.memory.slotVm vm = some copy.vm ∧
      scope.memory.slotRegion buffer = some copy.buffer ∧
      scope.faultTargets.find? (fun row => row.1.val == fault.val) = some (binding, copy.faultPc) ∧
      copy.bufferOffset = 0

theorem guestCopyElaboriert : GuestCopyElaboriertAussage := by
  intro scope tree copy resolved
  cases tree with
  | enterVm _ _ =>
    obtain ⟨slot, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨⟨_, _, id⟩, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    change (if scope.nestedVcpus.contains (slot, id) then some (.enterNestedVm slot id)
      else some (.enterVm slot id)) = (some (.copyVm copy) : Option GuestInstruction) at resolved
    by_cases nested : scope.nestedVcpus.contains (slot, id) = true
    · rw [if_pos nested] at resolved
      cases resolved
    · rw [if_neg nested] at resolved
      cases resolved
  | injectInterrupt _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | createNestedVcpu _ _ _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved
  | copyVm direction vm address count buffer fault =>
    obtain ⟨slot, knownVm, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨handle, knownBuffer, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨⟨label, pc⟩, knownFault, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases Option.some.inj resolved
    exact ⟨vm, buffer, fault, label, rfl, knownVm, knownBuffer, knownFault, rfl⟩
  | assignVmDevice _ _ =>
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨_, _, resolved⟩ := Option.bind_eq_some_iff.mp resolved
    cases resolved

def GuestCopyRealisiertAussage : Prop :=
  ∀ {scope tree text k code host copy s w plans u},
    GuestParse text tree → elaborateGuest scope tree = some (.copyVm copy) →
    let op : GuestProgramInstruction := .inr (.copyVm copy)
    let E := guestProgram k code host
    let c := entryContext
    code[(s.lokal c).pc]? = some op → s.status c = .laeuft →
      (copy.step k.plattform.ziel c s w plans u ↔
        E.system.ISchritt c s w plans u ∧ E.system.ImplSchritt c s w plans u)

theorem guestCopyRealisiert : GuestCopyRealisiertAussage := by
  intro scope tree text k code host copy s w plans u parsed elaborated op E c site live
  have head : E.system.kopf s c = some op := by
    simp only [E, guestProgram, guestProgramHead, GuestInstruction.enabled, live,
      if_pos (show c = entryContext from rfl), site, op, if_true]
  constructor
  · intro rule
    exact ⟨⟨op, head, rule⟩, ⟨op, head, rule⟩⟩
  · rintro ⟨⟨i, found, rule⟩, _⟩
    cases Option.some.inj (found.symm.trans head)
    exact rule

end Gabbro.Core.Ast.LowLevel
