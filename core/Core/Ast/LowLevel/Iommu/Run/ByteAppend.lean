module

public import Core.Ast.LowLevel.Iommu.Run.ByteBooking

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

/-- Invert the actual append of an authorized byte. The only other possible
    event is the lazy initial write immediately preceding it. -/
theorem ioByteAppend_exact {initial : Nat → UInt8} {actor : SpeicherAkteur Nat}
    {prior next : SpeicherGraph Nat UInt8} {events address op value}
    (append : Speicherfolge initial actor prior [ioByteLabel address op value] events next) :
    ∃ between init,
      Initialisierung initial (ioByteLabel address op value) prior init between ∧
      between.Schritt actor (ioByteLabel address op value) next ∧
      next.ev.drop prior.ev.length =
        init.map (fun e => ⟨e.1, e.2⟩) ++ [⟨actor, ioByteLabel address op value⟩] ∧
      next.ev[between.ev.length]? = some ⟨actor, ioByteLabel address op value⟩ := by
  cases append with
  | cons prepare commit tail =>
    cases tail
    refine ⟨_, _, prepare, commit, ?_, ?_⟩
    · rw [commit.ev, prepare.viele.ev, List.append_assoc, List.drop_left]
    · simp only [commit.ev, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]

/-- The read result is the value of the actual reads-from source. -/
theorem ioByteAppend_read {initial : Nat → UInt8} {actor : SpeicherAkteur Nat}
    {prior next : SpeicherGraph Nat UInt8} {events address value}
    (append : Speicherfolge initial actor prior [ioByteLabel address .read value] events next) :
    ∃ source : Fin next.ev.length, ∃ read : Fin next.ev.length,
      read.val + 1 = next.ev.length ∧
      next.graph.rf source read ∧ next.graph.schreibt source ∧
      next.graph.ort source = ioByteKey address ∧ (next.graph.lab source).geschrieben = value := by
  obtain ⟨between, _, _, commit, _, observed⟩ := ioByteAppend_exact append
  obtain ⟨inGraph, label⟩ := List.getElem?_eq_some_iff.mp observed
  let read : Fin next.ev.length := ⟨between.ev.length, inGraph⟩
  have readLabel : next.graph.lab read = ioByteLabel address .read value :=
    congrArg Speicher.Ereignis.lab label
  have reads : next.graph.liest read := by
    change (next.graph.lab read).art.liest
    rw [readLabel]
    trivial
  obtain ⟨source, rf⟩ := commit.vollstaendig read reads
  have sameLocation := commit.konsistent.wf.rf_ort _ _ rf
  have sameValue := commit.konsistent.wf.rf_wert _ _ rf
  change (next.graph.lab source).ort = (next.graph.lab read).ort at sameLocation
  rw [readLabel] at sameLocation sameValue
  exact ⟨source, read, (Speicher.Zustand.laenge_angehaengt commit.ev).symm, rf,
    commit.konsistent.wf.rf_schreibt _ _ rf, sameLocation, sameValue⟩

theorem ioByteAppend_write_exists (initial : Nat → UInt8) (actor : SpeicherAkteur Nat)
    {prior : SpeicherGraph Nat UInt8} (consistent : prior.graph.Konsistent)
    (complete : prior.graph.Vollstaendig) (address : Sicherheit.Adresse) (value : UInt8) :
    ∃ events next, Speicherfolge initial actor prior [ioByteLabel address (.write value) 0] events next := by
  let label := ioByteLabel address (.write value) 0
  obtain ⟨init, between, prepare⟩ := initialisierung_existiert initial label consistent complete
  obtain ⟨wellFormed, full⟩ := prepare.viele.gut consistent complete
  obtain ⟨next, write⟩ := Speicher.Zustand.schritt_ohne_lesen wellFormed full actor label False.elim
  exact ⟨init ++ [(actor, label)], next, .cons prepare write (.nil _)⟩

theorem ioByteAppend_read_exists (initial : Nat → UInt8) (actor : SpeicherAkteur Nat)
    {prior : SpeicherGraph Nat UInt8} (consistent : prior.graph.Konsistent)
    (complete : prior.graph.Vollstaendig) (address : Sicherheit.Adresse) :
    ∃ value events next, Speicherfolge initial actor prior [ioByteLabel address .read value] events next :=
  speicherzug_existiert initial actor consistent complete .lesen (ioByteKey address) .na 0
    (fun equality => by cases equality)

end Gabbro.Core.Ast.LowLevel
