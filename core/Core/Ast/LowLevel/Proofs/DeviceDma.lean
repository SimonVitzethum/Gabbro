module

public import Core.Ast.LowLevel.DeviceLoan

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Katalog Maschine

def DmaAussage : Prop :=
  (∀ k (binding : Binding k) c before event after,
    DmaStep binding c before event after →
    ∃ session access,
      event = .dma binding.object.endpoint access ∧
      binding.Lent before c session ∧ session.revocation = .live ∧
      session.region.loan.erlaubt access ∧
      (after.sessions binding.object).map LoanSession.pending = some (session.pending ++ [access])) ∧
  ∀ k (binding : Binding k) c before event after session,
    before.sessions binding.object = some session → session.revocation ≠ .live →
    ¬ DmaStep binding c before event after

theorem device_dma : DmaAussage := by
  constructor
  · intro k binding c before event after step
    cases step with
    | @issue session access allowed enabled =>
      exact ⟨session, access, rfl, allowed.1, allowed.2.1, allowed.2.2.2.2.2, by
        simp only [setSession, Function.update_self, Option.map_some]⟩
  · intro k binding c before event after session current revoked step
    cases step with
    | issue allowed enabled =>
      have equality := Option.some.inj (current.symm.trans allowed.1.1)
      exact revoked (equality.symm ▸ allowed.2.1)

def TakeBackAussage : Prop :=
  (∀ source : TakeBackSource, source.printPieces.map Text.PrintedToken.value = source.tokens ∧
    source.resume .quarantined = some source.handler) ∧
  (∀ k (binding : Binding k) c session before handle event after,
    takeBack binding c session before (.returned handle) event after →
    session.revocation = .synchronized ∧ session.pending = [] ∧
    after.sessions binding.object = none ∧ after.mappings binding.object = none ∧
    after.machine.buchung.geraet binding.object = some (c, .frei) ∧
    after.machine.leihen session.region.handle.objekt = .eigen ∧
    ¬ after.machine.rechte.Gueltig session.region.handle ∧
    after.machine.rechte.Gueltig handle) ∧
  ∀ k (binding : Binding k) c session before event after,
    takeBack binding c session before .quarantined event after →
    binding.Lent after c session ∧ after.mappings binding.object = none ∧ event = none

theorem device_takeBack : TakeBackAussage := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro k binding c session before handle event after step
    obtain ⟨lent, synchronized, unmapped, drained, _, _, refreshed, rfl⟩ := step
    refine ⟨synchronized, drained, ?_, unmapped, ?_, ?_, ?_, ?_⟩
    · simp only [returnRegion, setLoan, Function.update_self]
    · simp only [returnRegion, setLoan, setFrame, Function.update_self]
    · simp only [returnRegion, setLoan, Function.update_self]
    · intro old
      have previous := lent.2.2.2.2.2
      have advanced : before.machine.rechte.gen session.region.handle.objekt + 1 =
          session.region.handle.gen := by
        simpa only [returnRegion, setLoan, setFrame, Rechte.beleben, Rechte.widerrufen, eq_self, ite_true]
          using old.2
      omega
    · rw [refreshed]
      exact Rechte.ausgeben_gueltig _ _
  · intro k binding c session before event after step
    obtain ⟨lent, _, _, escaped, rfl⟩ := step
    exact ⟨lent, Function.update_self _ _ _, escaped⟩

/-- A quarantined region cannot be reached by DMA: the quarantining cut removes the
    mapping and leaves a non-live session, so no capability for the device exists. -/
def QuarantaeneKeinDmaAussage : Prop :=
  ∀ k (binding : Binding k) c session before event after,
    takeBack binding c session before .quarantined event after →
      ∀ session' access, session'.region.handle.objekt = session.region.handle.objekt →
        ¬ DmaBefugt binding after c session' access

theorem quarantaene_keinDma : QuarantaeneKeinDmaAussage := by
  intro k binding c session before event after step session' access _ sameCapability
  obtain ⟨lent, notLive, _, _, rfl⟩ := step
  have identical : session' = session := Option.some.inj (sameCapability.1.1.symm.trans lent.1)
  exact notLive (identical ▸ sameCapability.2.1)

/-- While a region is quarantined the code holds no rights to it; the loan ledger still
    records the region as lent to the device, not as owned by the context. -/
def QuarantaeneKeineWiederverwendungAussage : Prop :=
  ∀ k (binding : Binding k) c session before event after,
    takeBack binding c session before .quarantined event after →
      ¬ session.region.held after.machine c

theorem quarantaene_keineWiederverwendung : QuarantaeneKeineWiederverwendungAussage := by
  intro k binding c session before event after step owned
  obtain ⟨lent, _, _, _, rfl⟩ := step
  have leased : before.machine.leihen session.region.handle.objekt =
      .verliehen binding.object := lent.2.2.2.1
  have expected : (.verliehen binding.object : Maschine.Leihe Objekt) = .eigen := by
    simpa only [leased] using owned.2.1
  cases expected

end Gabbro.Core.Ast.LowLevel.Device
