module

public import Core.Ast.LowLevel.Mem.Enter.Copy
import Core.Ziel.Korrektheit.Beweise2.ZugriffSchrittExistiert

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine
open Ziel.Korrektheit.ZugriffSchritt (speicherzug_schreiben_existiert)

private theorem activeBound {copy : GuestCopySpan} {frame : MemFrame} {current : GuestCopyProgress}
    (active : copy.active frame = some current) :
    match current with
    | .reading snapshot => snapshot.length ≤ copy.count
    | .writing offset snapshot => offset ≤ copy.count ∧ snapshot.length = copy.count := by
  unfold GuestCopySpan.active at active
  obtain ⟨progress, _, active⟩ := Option.bind_eq_some_iff.mp active
  cases progress with
  | reading saved =>
    change (if saved.length ≤ copy.count then some (.reading saved) else none) = some current at active
    split at active
    · rename_i bounded
      cases Option.some.inj active
      exact bounded
    · cases active
  | writing offset saved =>
    change (if offset ≤ copy.count ∧ saved.length = copy.count then some (.writing offset saved) else none) =
      some current at active
    split at active
    · rename_i bounded
      cases Option.some.inj active
      exact bounded
    · cases active

private theorem guestCopyReadAvailable {copy : GuestCopySpan} {z : ZielDaten} {s : MemState}
    {c : Kontext} {span : BoundGuestCopySpan} {offset location : Nat}
    (authorized : copy.Source z s c span offset 0 location) :
    ∃ value, copy.Source z s c span offset value location ∧
      (s.SpeicherGut → ∃ events graph,
        Speicherfolge s.initial (.kontext c) s.graph [(.read value : GuestByteAccess).label location] events graph) := by
  by_cases good : s.SpeicherGut
  · obtain ⟨value, events, graph, recorded⟩ :=
      speicherzug_existiert s.initial (.kontext c) good.1 good.2 .lesen location .na 0
        (fun impossible => by cases impossible)
    refine ⟨value, ?_, fun _ => ⟨events, graph, recorded⟩⟩
    cases direction : copy.direction <;>
      simpa only [GuestCopySpan.Source, direction, GuestCopySpan.HostByte, GuestCopySpan.GuestByte,
        GuestMachineByteRight, GuestByteAccess.right] using authorized
  · exact ⟨0, authorized, fun honest => (good honest).elim⟩

theorem guestCopyProgress (copy : GuestCopySpan) (z : ZielDaten) (s : MemState) (c : Kontext) :
    ∃ (choice : Sum PUnit.{1} GuestDecision) (plans : List Plan) (next : MemState),
      copy.step z c s choice plans next := by
  let frame := s.lokal c
  have administrative {outcome}
      (step : copy.AdministrativeStep z s c (copy.active frame) outcome) :
      ∃ (choice : Sum PUnit.{1} GuestDecision) (plans : List Plan) (next : MemState),
        copy.step z c s choice plans next :=
    ⟨.inl (), [plan], _, outcome, step, rfl, rfl⟩
  cases active : copy.active frame with
  | none =>
    by_cases admitted : ∃ span, copy.bind z s c = some span ∧ copy.Preflight z s c span
    · obtain ⟨span, selected, ready⟩ := admitted
      exact administrative (by rw [active]; exact .begin selected ready)
    · exact administrative (by rw [active]; exact .initialFault admitted)
  | some progress =>
    cases progress with
    | reading snapshot =>
      by_cases collected : snapshot.length = copy.count
      · exact administrative (by rw [active]; exact .beginWriting collected)
      · have bounded : snapshot.length ≤ copy.count := activeBound active
        have pending := Nat.lt_of_le_of_ne bounded collected
        by_cases available : ∃ span location, copy.bind z s c = some span ∧
            copy.Source z s c span snapshot.length 0 location
        · obtain ⟨span, location, current, read⟩ := available
          obtain ⟨value, read, record⟩ := guestCopyReadAvailable read
          let action := GuestCopyByteAction.source snapshot.length value location
          refine ⟨.inr (action.decision copy), [(.read value : GuestByteAccess).plan location],
            _, _, action, _, _, active, rfl, .read current read record, rfl, rfl⟩
        · exact administrative (by rw [active]; exact .sourceFault pending available)
    | writing offset snapshot =>
      have ready : offset ≤ copy.count ∧ snapshot.length = copy.count := activeBound active
      obtain ⟨bounded, collected⟩ := ready
      by_cases complete : offset = copy.count
      · exact administrative (by rw [active]; exact .finish complete collected)
      · have pending := Nat.lt_of_le_of_ne bounded complete
        have inside : offset < snapshot.length := by rw [collected]; exact pending
        let value := snapshot[offset]'inside
        have saved : snapshot[offset]? = some value := List.getElem?_eq_getElem inside
        by_cases available : ∃ span location, copy.bind z s c = some span ∧
            copy.Destination z s c span offset value location
        · obtain ⟨span, location, current, write⟩ := available
          let action := GuestCopyByteAction.destination offset value location
          have record (good : s.SpeicherGut) : ∃ events graph,
              Speicherfolge s.initial (.kontext c) s.graph [(.write value : GuestByteAccess).label location]
                events graph := speicherzug_schreiben_existiert s.initial (.kontext c) good.1 good.2 location .na value
          refine ⟨.inr (action.decision copy), [(.write value : GuestByteAccess).plan location],
            _, _, action, _, _, active, rfl, .write current saved write record, rfl, rfl⟩
        · exact administrative (by rw [active]; exact .destinationFault saved pending available)

end Gabbro.Core.Ast.LowLevel
