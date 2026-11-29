/-
  The final deduction of `SpeicherGraphKopplungAussage` from the pinned single-run invariant
  `SpeicherGraphInvariantAussage`: for a public cell, `HatQuelle` of the graph at a cut is exactly a
  public write of that cell observed after the last crash boundary. With that invariant the graph
  coupling follows from the equivalence of the two low prefixes in `Kopplung`.
-/
module

public import Core.Beobachtung.Fluss.Beweise.Zugriff.GraphInvariante

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Plan)

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form}

/-- Release-equivalent prefixes have identical crash and write observations. -/
private theorem schreibSeitAbsturz_aequiv {d : Nat → Option (Freigabe Wert)} (x : Ort)
    {left right : List (NiedrigesEreignis Ort Wert Grund Form)}
    (related : List.Forall₂ (EreignisAequiv d) left right) :
    HatAbsturz left = HatAbsturz right ∧
      (SchreibSeitAbsturz x left ↔ SchreibSeitAbsturz x right) := by
  induction related with
  | nil => exact ⟨rfl, Iff.rfl⟩
  | @cons a b xs ys head tail ih =>
    have crash : AbsturzBeob a = AbsturzBeob b := by cases head <;> rfl
    have write : SchreibBeob x a = SchreibBeob x b := by cases head <;> rfl
    constructor
    · simp only [HatAbsturz, crash, ih.1]
    · simp only [SchreibSeitAbsturz, crash, ih.1, write, ih.2]

/-- The graph coupling follows from the pinned single-run invariant and the prefix equality already
     carried by `Kopplung`: for a public cell, `HatQuelle` of the graph at a cut equals a public write
     of that cell observed after the last crash boundary. -/
theorem speicherGraphKopplung_aus_invariante (inv : SpeicherGraphInvariantAussage) :
    SpeicherGraphKopplungAussage := by
  intro p plattform h₁ h₂ ρ₁ ρ₂ vergleich predictor t kopplung v w hv hw x hpub
  let E := p.einheit plattform
  have inv1base := inv p plattform (h := h₁) (ρ := ρ₁) vergleich.links predictor t x
  have inv2base := inv p plattform (h := h₂) (ρ := ρ₂) vergleich.rechts predictor t x
  rw [hv] at inv1base
  rw [hw] at inv2base
  have inv1 : HatQuelle v.graph x ↔ SchreibSeitAbsturz x (NiedrigeBeob E ρ₁ predictor t) := inv1base
  have inv2 : HatQuelle w.graph x ↔ SchreibSeitAbsturz x (NiedrigeBeob E ρ₂ predictor t) := inv2base
  have len : (NiedrigeBeob E ρ₁ predictor t).length = (NiedrigeBeob E ρ₂ predictor t).length :=
    kopplung.2.2
  have cov := kopplung.1
  have takeEq : (NiedrigeBeob E ρ₂ predictor t).take (NiedrigeBeob E ρ₁ predictor t).length =
      NiedrigeBeob E ρ₂ predictor t := List.take_of_length_le (le_of_eq len.symm)
  rw [takeEq] at cov
  exact inv1.trans ((schreibSeitAbsturz_aequiv x cov).2.trans inv2.symm)

/-- The coupling of public memory cells closes with no hypothesis: the invariant is proved. -/
theorem speicherGraphKopplung : SpeicherGraphKopplungAussage :=
  speicherGraphKopplung_aus_invariante speicherGraphInvariant

end Gabbro.Core.Beobachtung
