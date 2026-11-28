/-
  File:      core/Core/Ziel/Korrektheit/SchrankenAkzeptiert.lean
  Subject:   THE PROOF of `SchrankenAkzeptiertAussage`, the pinned bounds leg of the goal theorem
             (`Core/Ziel/Korrektheit/Zusammensetzung.lean`).

  The resource legs follow from the source loader, class transfers and restart rules.
  Plain source trees have no cost or hold ceiling and carry no time or per-pass marks.
-/
module

public import Core.Ziel.Korrektheit.Zusammensetzung
public import Core.Beobachtung.SchrankenB8
public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Maschinengrenzen
public import Core.Beobachtung.SchrankenBeweise.Durchlauf

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core
open Gabbro.Core.Beobachtung

/-- The per-pass obligations of an elaborated unit are vacuous: no context's local state carries a
    mark stand, so the start duty, every form duty and the shared protocol duty hold at every
    prefix. This supplies the premise of `durchlauf_aus_pflichten` without any per-pass rule work. -/
private theorem durchlaufPflichtenLeer (P : Katalog.Plattform) (t : Ast.Unit) :
    DurchlaufPflichten (einheitVon P t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h ρ lauf t' s hle sEq c m hmem
    change m ∈ ([] : List (Nat × Nat)) at hmem
    cases hmem
  · intro f h ρ lauf t' c w spur vor nach hyp vorEq kopf spurEq nachEq t'' s hle sEq c' m hmem
    change m ∈ ([] : List (Nat × Nat)) at hmem
    cases hmem
  · intro h ρ lauf t' w spur vor nach hyp vorEq spurEq wahl nachEq t'' s hle sEq c m hmem
    change m ∈ ([] : List (Nat × Nat)) at hmem
    cases hmem

/-- Every run of an accepted elaborated unit stays within its declared bounds. -/
theorem schrankenAkzeptiert (P : Katalog.Plattform) : SchrankenAkzeptiertAussage P := by
  intro t _ H ρ lauf
  let E := einheitVon P t
  have durchlauf : ∀ t', DurchlaufPrefix E ρ t' :=
    durchlauf_aus_pflichten (durchlaufPflichtenLeer P t) lauf
  have b8 : B8Abschluss E ρ := by
    refine ⟨?_, ?_, durchlauf, ?_⟩
    · intro l c a n own m hm
      change (none : Option Nat) = some m at hm
      cases hm
    · intro t' m hm
      change (none : Option Nat) = some m at hm
      cases hm
    · intro t' s sEq c m hmem
      change m ∈ ([] : List Zeitmarke) at hmem
      cases hmem
  have grenzen := b9_b21_aus_pflichten (elaborierteRessourcen P t).1 lauf
  exact b8_abschluss_imSchranken.mp
    ⟨b8, fun t s atCut => (grenzen t s atCut).2, fun t s atCut => (grenzen t s atCut).1⟩

end Gabbro.Core.Ziel.Korrektheit
