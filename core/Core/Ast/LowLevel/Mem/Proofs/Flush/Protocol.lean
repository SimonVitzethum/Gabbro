module

public import Core.Ast.LowLevel.Mem.Execution

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

theorem MemInstruction.shootdownSend_evaluate {target : ZielDaten} {s : MemState}
    {actor : Kontext} {core : Nat} {token : Zuruecknahme} {next : MemFrame}
    (eval : (MemInstruction.shootdownSend core token).evaluate target s actor = some next) :
    next = { s.lokal actor with shootdownSent := core + 1 } := by
  cases count : (s.lokal actor).physicalCores with
  | none =>
    simp only [MemInstruction.evaluate, count, Option.bind_eq_bind, Option.bind_none] at eval
    cases eval
  | some width =>
    simp only [MemInstruction.evaluate, count, Option.bind_eq_bind, Option.bind_some] at eval
    split at eval
    · simpa only [count] using (Option.some.inj eval).symm
    · cases eval

theorem MemInstruction.shootdownAck_evaluate {target : ZielDaten} {s : MemState}
    {actor owner : Kontext} {core : Nat} {id : Nat × Nat} {token : Zuruecknahme} {next : MemFrame}
    (eval : (MemInstruction.shootdownAck owner core id token).evaluate target s actor = some next) :
    actor = .handler core shootdownVector (Nat.pair id.1 id.2) ∧
    next = { s.lokal owner with
      tlb := (s.lokal owner).invalidate core token
      shootdownAcks := ⟨core, id, (s.lokal owner).pc, token⟩ :: (s.lokal owner).shootdownAcks } := by
  cases count : (s.lokal owner).physicalCores with
  | none =>
    simp only [MemInstruction.evaluate, count, Option.bind_eq_bind, Option.bind_none] at eval
    cases eval
  | some width =>
    simp only [MemInstruction.evaluate, count, Option.bind_eq_bind, Option.bind_some] at eval
    split at eval
    · rename_i guard
      exact ⟨guard.1, by simpa only [count] using (Option.some.inj eval).symm⟩
    · cases eval

/-- The checked head exposes the instruction chosen from the source site, or the active handler. -/
theorem memHead_auswahl {target : ZielDaten} {code : List MemInstruction} {s : MemState}
    {c : Kontext} {op : MemInstruction} (head : memHead target code s c = some op) :
    s.status c = .laeuft ∧ (op.evaluate target s c).isSome = true ∧
    ((c = entryContext ∧ ∃ source, code[(s.lokal c).pc]? = some source ∧
        source.dispatch (s.lokal c) = some op) ∨
      (c ≠ entryContext ∧ memHandlerHead code s c = some op)) := by
  unfold memHead at head
  cases live : s.status c with
  | ruht | beendet =>
    rw [live] at head
    cases head
  | laeuft =>
    have checked (chosen : MemInstruction)
        (evaluated : (if (chosen.evaluate target s c).isSome then some chosen else none) =
          some op) : chosen = op ∧ (op.evaluate target s c).isSome = true := by
      split at evaluated
      · rename_i enabled
        cases Option.some.inj evaluated
        exact ⟨rfl, enabled⟩
      · cases evaluated
    by_cases entry : c = entryContext
    · simp only [live, if_pos entry, Option.bind_eq_bind] at head
      obtain ⟨source, atSite, chose⟩ := Option.bind_eq_some_iff.mp head
      obtain ⟨chosen, selected, evaluated⟩ := Option.bind_eq_some_iff.mp chose
      obtain ⟨rfl, enabled⟩ := checked chosen evaluated
      exact ⟨rfl, enabled, Or.inl ⟨entry, source, atSite, selected⟩⟩
    · simp only [live, if_neg entry, Option.bind_eq_bind] at head
      obtain ⟨chosen, selected, evaluated⟩ := Option.bind_eq_some_iff.mp head
      obtain ⟨rfl, enabled⟩ := checked chosen evaluated
      exact ⟨rfl, enabled, Or.inr ⟨entry, selected⟩⟩

theorem MemInstruction.dispatch_flush {source : MemInstruction} {frame : MemFrame}
    {name : Identifier} {count : Nat} (site : frame.pc ≠ 0)
    (topology : frame.physicalCores = some count)
    (selected : source.dispatch frame = some (.flushSpace name)) :
    source = .flushSpace name ∧ ∃ token, frame.boundToken name = some token ∧
      count ≠ 0 ∧ (List.range count).all (frame.hasAcknowledged token) = true := by
  simp only [dispatch, if_neg site] at selected
  cases source <;> try cases selected
  case flushSpace original =>
    simp only [topology] at selected
    obtain ⟨token, bound, selected⟩ := Option.bind_eq_some_iff.mp selected
    split at selected
    · cases selected
    · rename_i positive
      split at selected
      · cases selected
      · split at selected
        · rename_i acknowledged
          cases Option.some.inj selected
          exact ⟨rfl, token, bound, positive, acknowledged⟩
        · cases selected

theorem memHandlerHead_ack {code : List MemInstruction} {s : MemState} {c owner : Kontext}
    {core : Nat} {id : Nat × Nat} {token : Zuruecknahme}
    (head : memHandlerHead code s c = some (.shootdownAck owner core id token)) :
    owner = entryContext ∧ ∃ send, memDeliveredSend s id = some send ∧
      send.ist id.1 core shootdownVector = true ∧
      send.shootdown = some ((s.lokal owner).pc, token) ∧ (s.kerne core).laeuft = some c := by
  cases c <;> try cases head
  case handler k vector instanceId =>
    simp only [memHandlerHead, memHandlerHeadFor, ↓reduceIte, Option.bind_eq_bind] at head
    obtain ⟨source, _, head⟩ := Option.bind_eq_some_iff.mp head
    cases source <;> try cases head
    case flushSpace name =>
      obtain ⟨bound, _, head⟩ := Option.bind_eq_some_iff.mp head
      obtain ⟨send, delivered, head⟩ := Option.bind_eq_some_iff.mp head
      split at head
      · rename_i guard
        cases Option.some.inj head
        exact ⟨rfl, send, delivered, guard.2.2.1, guard.2.2.2, guard.1⟩
      · cases head

theorem memHandlerHead_site {code : List MemInstruction} {s : MemState} {c : Kontext}
    {op : MemInstruction} (head : memHandlerHead code s c = some op) :
    ∃ name core id token, code[(s.lokal entryContext).pc]? = some (.flushSpace name) ∧
      op = .shootdownAck entryContext core id token := by
  cases c <;> try cases head
  case handler k vector instanceId =>
    simp only [memHandlerHead, memHandlerHeadFor, ↓reduceIte, Option.bind_eq_bind] at head
    obtain ⟨source, site, head⟩ := Option.bind_eq_some_iff.mp head
    cases source <;> try cases head
    case flushSpace name =>
      obtain ⟨token, _, head⟩ := Option.bind_eq_some_iff.mp head
      obtain ⟨_, _, head⟩ := Option.bind_eq_some_iff.mp head
      split at head
      · exact ⟨name, k, Nat.unpair instanceId, token, site, (Option.some.inj head).symm⟩
      · cases head

theorem memHead_singleton {target : ZielDaten} {op : MemInstruction} {s : MemState}
    {c : Kontext} :
    memHead target [op] s c = some op ↔
      s.status c = .laeuft ∧ c = entryContext ∧ (s.lokal c).pc = 0 ∧
        (op.evaluate target s c).isSome = true := by
  constructor
  · intro head
    obtain ⟨running, checked, chose⟩ := memHead_auswahl head
    rcases chose with ⟨entry, source, atSite, _⟩ | ⟨_, handler⟩
    · have inRange := (List.getElem?_eq_some_iff.mp atSite).1
      change (s.lokal c).pc < 1 at inRange
      exact ⟨running, entry, Nat.lt_one_iff.mp inRange, checked⟩
    · obtain ⟨name, core, id, token, atSite, rfl⟩ := memHandlerHead_site handler
      have inRange := (List.getElem?_eq_some_iff.mp atSite).1
      change (s.lokal entryContext).pc < 1 at inRange
      rw [Nat.lt_one_iff.mp inRange] at atSite
      cases atSite
  · rintro ⟨hs, rfl, hpc, he⟩
    simp only [memHead, hs, if_pos rfl, hpc, List.getElem?_cons_zero, Option.bind_eq_bind,
      Option.bind_some, MemInstruction.dispatch, he, if_true]

theorem memHead_ack {target : ZielDaten} {code : List MemInstruction} {s : MemState}
    {c owner : Kontext} {core : Nat} {id : Nat × Nat} {token : Zuruecknahme}
    (head : memHead target code s c = some (.shootdownAck owner core id token)) :
    owner = entryContext ∧ ∃ send, memDeliveredSend s id = some send ∧
      send.ist id.1 core shootdownVector = true ∧
      send.shootdown = some ((s.lokal owner).pc, token) ∧ (s.kerne core).laeuft = some c := by
  obtain ⟨_, enabled, choice⟩ := memHead_auswahl head
  rcases choice with ⟨entry, _, _, _⟩ | ⟨_, handler⟩
  · obtain ⟨frame, eval⟩ := Option.isSome_iff_exists.mp enabled
    have actor := (MemInstruction.shootdownAck_evaluate eval).1
    rw [entry] at actor
    cases actor
  · exact memHandlerHead_ack handler

end Gabbro.Core.Ast.LowLevel
