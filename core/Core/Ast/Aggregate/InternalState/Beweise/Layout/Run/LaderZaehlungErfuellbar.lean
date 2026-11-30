/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungErfuellbar.lean
  Subject:   Joint satisfiability of the run premise bundle whose counting leg is
              `LaderZaehlung`, stated over an ARBITRARY source unit with the single
              small premise that its elaborated image is valid. A conforming run
              exists for that unit and its fragment code equals the elaborated
              program by definition, so the bundle is non-degenerate: the unit may
              contain executing calls and iterating loops. No per-program witness
              or kernel evaluation is used.
  -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderInstalls
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageBruecke
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.KeinVerlaengert
public import Core.Maschine.Schritte.StartBasis
public import Core.Ziel.Korrektheit.Beweise.BildGueltig
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung
open Gabbro.Core.Ziel.Korrektheit

/-- A prefix of a command list that never extends the global store extends it
    nowhere either: its extension count is zero. -/
private theorem zaehleVerlaengert_take_null {code : List Befehl}
    (h : KeinVerlaengertCode code) (pc : Nat) :
    zaehleVerlaengert (code.take pc) = 0 := by
  induction code generalizing pc with
  | nil => simp only [List.take_nil, zaehleVerlaengert]
  | cons b rest ih =>
      cases pc with
      | zero => simp only [List.take_zero, zaehleVerlaengert]
      | succ pc =>
          have hb : verlaengertGlobale b = false := h 0 b rfl
          have hr : KeinVerlaengertCode rest := by
            intro i x lookup
            exact h (i + 1) x (by simpa using lookup)
          change zaehleVerlaengert (b :: rest.take pc) = 0
          simp only [zaehleVerlaengert, hb, Bool.false_eq_true, if_false, Nat.zero_add,
            ih hr]

/-- The premise bundle of `funktionenPassen_lauf_ohne_installs` and
    `funktionsEintritt_laenge_lauf_ohne_installs` is jointly satisfiable for every
    source unit whose elaborated image is valid. The single premise is the image
    validity already supplied by `bildGueltig`; the run is supplied generically by
    `lauf_erfuellbar`, and the code equation is definitional for every unit, so the
    witness is not tied to an empty fixture and may execute calls and loop backs.
    The counting leg is no longer a premise: `LaderZaehlung_aus_lauf` supplies it at
    every reached frame. -/
theorem LaderZaehlung_erfuellbar (P : Plattform) (u : Ast.Unit)
    (bild : (einheitVon P u).bild.gueltig (einheitVon P u).katalog.plattform.ziel) :
    ∃ (bounds : Beobachtung.Schrankendaten Nat Rahmen) (h : Katalog.Umgebung)
      (ρ : Lauf ((fragment .unit u).einheit P bounds)),
      Laeufe ((fragment .unit u).einheit P bounds) h ρ ∧
      (fragment .unit u).code = (programm u).code := by
  obtain ⟨h, s, hw, ρ, zul, fair, run, sameStart, sameHw⟩ :=
    lauf_erfuellbar (E := (fragment .unit u).einheit P)
      (by
        change KatalogWohlgeformt P.katalog
        exact Plattform.katalog_wohlgeformt P)
      (by
        change (einheitVon P u).bild.gueltig (einheitVon P u).katalog.plattform.ziel
        exact bild)
  exact ⟨.leer, h, ρ, run, rfl⟩

end Gabbro.Core.Ast.InternalState
