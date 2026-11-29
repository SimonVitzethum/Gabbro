module

public import Core.Ast.LowLevel.Mem.Proofs.Flush.Origins

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The interrupt notification is recorded under the actual raise occurrence.
    Handler dispatch reads the payload through its external delivery receipt. -/
def DmaFaultRunAussage : Prop :=
  ∀ {k code virtHost} {unit : IommuDiscovery k} env (run : MemRun k code virtHost (some unit)),
    Laeufe (memProgram k code virtHost (some unit)) env run →
    (∀ cut before after request index core position priority spur,
      MemStepAt run cut before
        (.iommu ⟨unit.unitId, .notify request index core position priority⟩ none, spur) after →
      ∃ bus newBus atIndex fault,
        before.iommu = some bus ∧ after.iommu = some newBus ∧
        bus.faults[atIndex]? = some fault ∧
        (run.hw.angebot cut).interrupts[position]? =
          some (.erhoben core (.maskierbar bus.visible.faultVector priority)) ∧
        newBus.faults = bus.faults.eraseIdx atIndex ∧
        newBus.notifications = bus.notifications ++ [((cut, position), fault)] ∧
        after.graph = before.graph ∧ after.lokal = before.lokal) ∧
    (∀ cut before after core vector (id : Nat × Nat) fault spur,
      let handler := Kontext.handler core vector (Nat.pair id.1 id.2)
      memDeliveredIoFault before id = some fault →
      (before.lokal handler).ioFaultPayload = none →
      MemStepAt run cut before (.kontext handler (), spur) after →
      ∃ body, (before.lokal entryContext).ioFaultEntry = some body ∧
        (after.lokal handler).pc = max ((before.lokal handler).pc + 1) body ∧
        (after.lokal handler).result = some (.ioFault fault.info) ∧
        (after.lokal handler).ioFaultPayload = some id ∧
        (∀ other, other ≠ handler → after.lokal other = before.lokal other)) ∧
    (∀ cut before after core vector (id : Nat × Nat) spur,
      let handler := Kontext.handler core vector (Nat.pair id.1 id.2)
      KehrtZurueck before handler core →
      (memProgram k code virtHost (some unit)).system.kopf before handler =
        some (.finishDmaFault core vector id) →
      MemStepAt run cut before (.kontext handler (), spur) after →
      after.status handler = .beendet (.wert 0) ∧ after.kerne core = (before.kerne core).zurueck)

theorem dmaFaultRun : DmaFaultRunAussage := by
  intro k code virtHost unit env run _
  refine ⟨?_, ?_, ?_⟩
  · intro cut before after request index core position priority spur atCut
    have transition := atCut.2.2.2
    cases transition with
    | iommu step =>
      obtain ⟨_, bus, controller, _, _, _, action⟩ := step
      obtain ⟨_, signal, _, _, atIndex, fault, _, lookup, post⟩ :=
        (show _ from action)
      rw [post]
      exact ⟨bus, _, atIndex, fault, controller, rfl, lookup, signal, rfl, rfl, rfl, rfl⟩
  · intro cut before after core vector id fault spur handler receipt vacant atCut
    obtain ⟨op, frame, head, evaluate, _, successor⟩ := memKontextSchrittGenau atCut.2.2.2
    have notEntry : handler ≠ entryContext := fun impossible => nomatch impossible
    have actual : memHandlerHead code before handler true = some op := by
      change memHead k.plattform.ziel code before handler true = some op at head
      cases live : before.status handler with
      | ruht | beendet =>
        rw [memHead, live] at head
        cases head
      | laeuft =>
        simp only [memHead, live, if_neg notEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at head
        obtain ⟨candidate, found, selected⟩ := head
        split at selected
        · cases Option.some.inj selected
          exact found
        · cases selected
    change memHandlerHead code before (.handler core vector (Nat.pair id.1 id.2)) true = some op at actual
    simp only [memHandlerHead, Bool.not_true, Bool.false_eq_true, if_false,
      Nat.unpair_pair, receipt, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff, ← show handler = .handler core vector (Nat.pair id.1 id.2) from rfl,
      vacant, Option.map_eq_some_iff] at actual
    cases busFound : before.iommu with
    | none =>
      simp only [busFound, Option.bind_none] at actual
      cases actual
    | some bus =>
      simp only [busFound, Option.bind_some] at actual
      split at actual
      · cases actual
      obtain ⟨body, declared, rfl⟩ := Option.map_eq_some_iff.mp actual
      simp only [MemInstruction.evaluate, vacant, and_true, if_pos (show
        handler = .handler core vector (Nat.pair id.1 id.2) from rfl)] at evaluate
      cases Option.some.inj evaluate
      rw [successor]
      refine ⟨body, declared, ?_, ?_, ?_, ?_⟩
      · simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance, Function.update_self]
      · simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance, Function.update_self]
      · simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance, Function.update_self]
      · intro other different
        simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance,
          Function.update_of_ne different]
  · intro cut before after core vector id spur handler active resolved atCut
    obtain ⟨op, frame, head, _, _, successor⟩ := memKontextSchrittGenau atCut.2.2.2
    have same := Option.some.inj (head.symm.trans resolved)
    subst op
    rw [successor]
    have ready : ((MemInstruction.finishDmaFault core vector id).interior frame handler before).kerne =
        before.kerne := rfl
    rw [MemInstruction.successor, KehrtZurueck.abschluss active ready]
    exact ⟨by simp only [Zustandsrueckkehr, MemInstruction.interior, Function.update_self],
      by simp only [Zustandsrueckkehr, Function.update_self, ready]⟩

end Gabbro.Core.Ast.LowLevel
