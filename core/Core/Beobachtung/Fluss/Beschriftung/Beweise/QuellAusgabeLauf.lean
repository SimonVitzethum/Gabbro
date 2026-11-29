module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellJournal
public import Core.Beobachtung.Fluss.Beschriftung.Leck
public import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik Katalog Maschine

private def emitLocalName : Identifier :=
  keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

private def outputLocal : Local [⟨emitLocalName, .int 7 7, false, false, false⟩] (.int 7 7) := .here

private def emitUnit : Ast.Unit :=
  let body := Block.step
    (Stmt.letValue (result := none) (scope := []) emitLocalName (by intro same; cases same) (.lit 7))
    (.step (.emit 0 outputLocal ⟨trivial, trivial⟩) .done)
  ⟨[], .step (.function mainName mainName_direct [] none (fun _ h => nomatch h)
    none (.braces body) List.nodup_nil (fun h => nomatch h) none) .done⟩

private theorem emitUnitCode :
    (fragment .unit emitUnit).code =
      [.definiere mainName [] none 0 6 false [] none, .literal 0 7, .binden emitLocalName 0,
        .emit 0 0, .blockEnde 1, .rueckVoid, .starte mainName, .ende] := rfl

private theorem emitUnitAccepted :
    Annahme.Quelle.Akzeptiert (elaborieren .x86_64 (category := .unit) emitUnit) := by
  apply (Annahme.Quelle.akzeptiert_elaboriert_iff .x86_64 emitUnit).2
  apply Fragment.akzeptiert_ohne_bedarf _ _ rfl
  · intro ins member
    rw [emitUnitCode] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h <;> subst ins
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  · intro ins member frame
    rw [emitUnitCode] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h <;> subst ins <;> rfl

theorem quellAusgabeLauf : QuellAusgabeLaufAussage := by
  let E := elaborieren .x86_64 (category := .unit) emitUnit
  let start := leererStart
  let s₀ := (I.startzustand E start).2
  let header := Befehl.definiere mainName [] none 0 6 false [] none
  let launch := Befehl.starte mainName
  let literal := Befehl.literal 0 7
  let bind := Befehl.binden emitLocalName 0
  let emit := Befehl.emit 0 0
  let s₁ := header.nach eintritt s₀
  let s₂ := launch.nach eintritt s₁
  let s₃ := literal.nach eintritt s₂
  let s₄ := bind.nach eintritt s₃
  have step₁ : E.system.ISchritt eintritt s₀ () [plan] s₁ := ⟨header, rfl, rfl, rfl⟩
  have step₂ : E.system.ISchritt eintritt s₁ () [plan] s₂ := ⟨launch, rfl, rfl, rfl⟩
  have step₃ : E.system.ISchritt eintritt s₂ () [plan] s₃ := ⟨literal, rfl, rfl, rfl⟩
  have step₄ : E.system.ISchritt eintritt s₃ () [plan] s₄ := ⟨bind, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₄ :=
    .schritt _ _ _ (.schritt _ _ _ (.schritt _ _ _ (.schritt _ _ _ .start step₁) step₂) step₃) step₄
  let text := Ast.print (category := .unit) emitUnit
  have meaning : Ast.Semantik.Bezeichnet .x86_64 .unit text E := by
    refine ⟨emitUnit, Ast.parse_print (category := .unit) _, rfl, ⟨List.nodup_nil, ?_⟩, ?_⟩
    · intro row member
      exact (List.not_mem_nil member).elim
    · rfl
  refine ⟨.x86_64, text, E, meaning, emitUnitAccepted,
    start, s₀, emit, eintritt, s₄, (), plan, emit.nach eintritt s₄, 0, 7,
    I.start_ok E rfl, reached, ⟨rfl, rfl, rfl⟩, oeffentlich_leer, ?_⟩
  exact List.mem_singleton_self _

theorem quellAusgabe : QuellAusgabeAussage :=
  quellAusgabe_zusammensetzen quellAusgabeLauf

end Gabbro.Core.Beobachtung
