module

public import Core.Ast.Aggregate.InternalState.Ingress

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog Aussen

/-- A hosted register question whose single catalogue access is the read of its own handle. -/
def probeFrage : Frage :=
  ⟨.hosted, ⟨0, ⟨⟨.hosted, 0⟩, 0⟩, [.read]⟩, [], .registerRead 0⟩

/-- A commit-valid ok answer carrying exactly the accessed origin and the integer value zero. -/
def probeAntwort : Antwort :=
  ⟨⟨⟨.hosted, 0⟩, 0⟩, [⟨⟨.hosted, 0⟩, 0⟩], .ok (.register 0)⟩

def probeEreignis : AntwortEreignis :=
  ⟨1, 0, 0, probeFrage, probeAntwort⟩

theorem probe_gueltig : AntwortEreignis.gueltigBeiCommit Plattform.x86_64 probeEreignis := by
  rw [AntwortEreignis.gueltigBeiCommit, Antwort.commitGueltig]
  left
  intro t member
  simp only [probeFrage, probeEreignis, Frage.zugriffe, AussenOperation.required,
    List.mem_cons, List.not_mem_nil, or_false] at member
  subst t
  simp only [probeEreignis, probeAntwort, List.mem_singleton]

theorem probe_uebersetzt : Antwort.uebersetzt probeFrage probeAntwort = some (registerWert 0) :=
  Antwort.uebersetzt_von_ok probeFrage probeAntwort (.register 0) rfl rfl

theorem probe_ganzzahl : alsGanzzahl (registerWert 0) = some ⟨0, 0, ⟨0, le_rfl, le_rfl⟩⟩ := by
  rfl

theorem probe_erfolg : (validateReply 0 0 probeFrage probeAntwort).isSome = true := by
  rw [validateReply, probe_uebersetzt]
  change (do
      let number ← alsGanzzahl (registerWert 0)
      validateInteger 0 0 (ausAntwort probeAntwort number.zahl.wert)).isSome = true
  rw [probe_ganzzahl]
  change (validateInteger 0 0 (ausAntwort probeAntwort 0)).isSome = true
  unfold validateInteger
  rw [show (ausAntwort probeAntwort 0).inhalt = (0 : Int) from rfl]
  obtain ⟨t, ht, _⟩ := (narrowResult 0 0 0).1.mpr rfl
  rw [ht]
  rfl

theorem probe_fehlschlag : validateReply 1 1 probeFrage probeAntwort = none := by
  rw [validateReply, probe_uebersetzt]
  change (do
      let number ← alsGanzzahl (registerWert 0)
      validateInteger 1 1 (ausAntwort probeAntwort number.zahl.wert)) = none
  rw [probe_ganzzahl]
  change validateInteger 1 1 (ausAntwort probeAntwort 0) = none
  unfold validateInteger
  rw [show (ausAntwort probeAntwort 0).inhalt = (0 : Int) from rfl]
  have hn : narrow 1 1 0 = none := (narrowResult 1 1 0).2.mpr rfl
  rw [hn]
  rfl

end Gabbro.Core.Ast.InternalState
