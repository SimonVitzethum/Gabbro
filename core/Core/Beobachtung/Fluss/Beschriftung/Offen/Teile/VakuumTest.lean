module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.Teile.PauseAusQuelle
public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellVergleich

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Zustand Plan)

theorem quellVergleichFaden_vakuum_test : QuellVergleichFadenAussage := by
  intro p platform z accepted flow h₁ h₂ ρ₁ ρ₂ vergleich predictor t c w spur vor
    zustand₁ kopf₁ spurGlied₁ kopplung
  have gut : (Befehl.faden z).Klassengut := quellkopfKlassengut accepted kopf₁
  rcases gut with priv | ⟨zug, eq⟩
  · exfalso
    cases z <;> simp only [Befehl.Privat, Befehl.klasse,
      Ast.Semantik.Fadenform.klasse, reduceCtorEq, or_false, or_true, false_or, true_or] at priv
  · cases eq

end Gabbro.Core.Beobachtung
