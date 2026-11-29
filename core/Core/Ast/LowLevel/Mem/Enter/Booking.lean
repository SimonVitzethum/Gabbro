module

public import Core.Ast.LowLevel.Mem.Enter.Facts

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher Sicherheit

private theorem guestByteBookedAddress {s c access physical location}
    (right : GuestMachineByteRight s c access physical location) :
    ∃ address,
      (guestMachineSetup.speicherGriff s c location).map (fun g => ⟨g, (Nat.unpair location).2⟩) =
        some address ∧
      Speicherzugriff s c (access.label location) address := by
  obtain ⟨binding, g, found, holds⟩ := right
  have booked := binding.booked
  obtain ⟨_, _, _, ⟨other, resolved, object, valid, _⟩, _⟩ := binding
  change guestMachineSetup.speicherGriff s c location = some other at resolved
  have same := Option.some.inj (resolved.symm.trans found)
  subst other
  have own : (s.buchung.umfang g.objekt)[(Nat.unpair location).2]? = some location := object.symm ▸ booked
  refine ⟨⟨g, (Nat.unpair location).2⟩, by rw [found]; rfl, valid, ?_, ?_, ?_⟩
  · cases access <;> exact own
  · cases access with
    | read _ | execute _ => exact fun _ => holds
    | write _ => intro absent; cases absent
  · cases access with
    | read _ | execute _ => intro absent; cases absent
    | write _ => exact fun _ => holds

private theorem guestByteBookedTrace {s c access physical location trace next}
    (right : GuestMachineByteRight s c access physical location)
    (memory : Speicherfolge s.initial (.kontext c) s.graph [access.label location] trace.speicher next.graph)
    (state : next = { bookGuestByte s c location with graph := next.graph }) :
    ZugriffGebucht s next trace := by
  classical
  obtain ⟨address, resolved, authorized⟩ := guestByteBookedAddress right
  have place : (access.label location).ort = location := by cases access <;> rfl
  have internal : (access.label location).art ≠ .aussen := by cases access <;> intro eq <;> cases eq
  have layout {events graph}
      (follow : Speicherfolge s.initial (.kontext c) s.graph [access.label location] events graph) :
      (HatQuelle s.graph location ∧ events = [(.kontext c, access.label location)]) ∨
      (¬ HatQuelle s.graph location ∧
        events = [(.initial location, ⟨.schreiben, location, (access.label location).modus,
          s.initial location, s.initial location⟩), (.kontext c, access.label location)]) := by
    cases follow with
    | cons first append rest =>
      cases rest
      cases first with
      | ohne existing =>
        rcases existing with outside | source
        · exact (internal outside).elim
        · exact Or.inl ⟨place ▸ source, rfl⟩
      | erste _ fresh _ =>
        rw [place] at fresh
        exact Or.inr ⟨fresh, by simp only [place, List.singleton_append]⟩
  have ledger (i : Nat)
      (index : s.graph.ev.length + i = s.graph.ev.length + (if HatQuelle s.graph location then 0 else 1)) :
      next.buchung.adresse (s.graph.ev.length + i) = some address := by
    rw [state]
    change (Function.update s.buchung.adresse _ _) _ = _
    rw [index, Function.update_self]
    exact resolved
  intro i actor label recorded _
  rcases layout memory with ⟨source, events⟩ | ⟨fresh, events⟩
  · rw [events] at recorded
    cases i with
    | zero =>
      cases recorded
      exact ⟨address, ledger 0 (by rw [if_pos source]), authorized⟩
    | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at recorded
      cases recorded
  · rw [events] at recorded
    cases i with
    | zero =>
      cases recorded
      refine ⟨rfl, Or.inl ⟨c, access.label location, ?_, internal, place⟩⟩
      rw [events]
      exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    | succ i =>
      cases i with
      | zero =>
        cases recorded
        exact ⟨address, ledger 1 (by rw [if_neg fresh]), authorized⟩
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at recorded
        cases recorded

/-- Every real guest memory event has the booked capability and offset used by RC11; any
    lazily materialised initial write belongs to the same guest byte action. -/
def GuestEnterBookingAussage : Prop :=
  ∀ {k code host vmId cpuId hw t s next c w trace},
    let E := guestProgram k code host
    E.system.kopf s c = some (.inr (.enterVm vmId cpuId)) →
    ImplSchritt E.einrichtung E.system k hw t s (.kontext c w, trace) next →
    ZugriffGebucht s next trace

theorem guestEnterBooking : GuestEnterBookingAussage := by
  intro k code host vmId cpuId hw t s next c w trace E head step
  obtain ⟨_, _, _, action⟩ := guestEnterFrame head step
  rcases action with ⟨_, _, _, _, _, _, _, right, memory, state⟩ |
    ⟨_, _, _, empty, _⟩ | ⟨_, _, _, _, _, _, _, _, empty, _⟩
  · exact guestByteBookedTrace right memory state
  · intro i actor label recorded _
    rw [empty] at recorded
    cases recorded
  · intro i actor label recorded _
    rw [empty] at recorded
    cases recorded

end Gabbro.Core.Ast.LowLevel
