module

public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Expression.ReleaseProjection

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik

/-- A checked declaration binds each well-typed journal value to the declared site,
    source label and result of the pure projection. -/
def QuellFreigabeProjektionsAussage : Prop :=
  (∀ (projektion : ReleaseProjektion) rest,
    ReleaseProjektionReads projektion.eingang.1 projektion.eingang.2
      (projektion.printPieces.map Text.PrintedToken.value ++ rest) projektion rest) ∧
  (∀ (d : ReleaseDekl) kanal wert (vor nach : List (Ausgabe Int)),
    d.anhaengen vor wert = some nach →
      d.pruefe = true ∧ d.gilt (d.freigabe kanal) ∧
      nach = vor ++ [.freigabe d.stelle d.quelle wert] ∧
      ∃ sichtbar, d.projektion.auswerten wert = some sichtbar ∧
        (d.freigabe kanal).projektion wert = sichtbar)

theorem quellFreigabeProjektionsAussage_beweis : QuellFreigabeProjektionsAussage := by
  refine ⟨fun p _ => p.printReads, ?_⟩
  intro d kanal wert vor nach recorded
  unfold ReleaseDekl.anhaengen at recorded
  by_cases checked : d.pruefe = true
  · rw [ite_eq_left checked] at recorded
    have labels : d.ziel ⊆ d.quelle := (decide_eq_true_iff.mp checked).2
    cases value : d.projektion.auswerten wert with
    | none => simp only [value, Option.map_none, reduceCtorEq] at recorded
    | some sichtbar =>
      have entry : nach = vor ++ [.freigabe d.stelle d.quelle wert] := by
        apply Option.some.inj
        simpa only [value, Option.map_some] using recorded.symm
      refine ⟨checked, ⟨rfl, labels, rfl⟩, entry, sichtbar, rfl, ?_⟩
      simp only [ReleaseDekl.freigabe, value, Option.getD_some]
  · simp only [ite_eq_right checked, reduceCtorEq] at recorded

/-- Two genuinely different high values can share one authorized view. -/
def QuellFreigabeProjektionsErfuellbarAussage : Prop :=
  ∃ (d : ReleaseDekl) (vor : List (Ausgabe Int)) (left right : Int),
    vor ≠ [] ∧ d.pruefe = true ∧ oeffentlich d.quelle = false ∧ left ≠ right ∧
    d.anhaengen vor left = some (vor ++ [.freigabe d.stelle d.quelle left]) ∧
    d.anhaengen vor right = some (vor ++ [.freigabe d.stelle d.quelle right]) ∧
    (d.freigabe 0).projektion left = (d.freigabe 0).projektion right

theorem quellFreigabeProjektions_erfuellbar : QuellFreigabeProjektionsErfuellbarAussage := by
  let d : ReleaseDekl := ⟨0, Pegel.geheim.zuEtikett, Pegel.offen.zuEtikett,
    ⟨mainName, mainName_direct.1, (0, 1), (0, 0), .lit 0⟩⟩
  refine ⟨d, [.wert 0 41], 0, 1, List.cons_ne_nil _ _, rfl, pegel_secret_verborgen,
    ?_, rfl, rfl, rfl⟩
  intro gleich
  exact Nat.zero_ne_one (Int.ofNat.inj gleich)

/-- Identity uses the same declaration mechanism and preserves the entire value in range. -/
theorem releaseProjektion_identitaet (name : Identifier) (ordinary : ordinaryLocal name)
    (wert : Zahl lo hi) :
    (ReleaseProjektion.mk name ordinary (lo, hi) (lo, hi)
      (.variable .here ⟨True.intro, True.intro⟩ ordinary)).auswerten wert.wert = some wert.wert := by
  have passt := And.intro wert.unten wert.oben
  simp only [ReleaseProjektion.auswerten, dif_pos passt, Expr.wert, releaseProjektionsUmgebung]
  rfl

end Gabbro.Core.Beobachtung
