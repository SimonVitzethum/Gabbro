module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.VorwaertsZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RufProfil

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The corrected forward-edge row obligation. It carries exactly the premises
    of the pinned tick proposition: a finite accepted unit with an estimate, a
    loaded run, a good ordered installed frame. Units without a main function,
    which refute the unconditional obligation, are excluded by the estimate. -/
def vorwaertsRestPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile) (E : Nat),
    EndlichAkzeptiertAussage P u tab z → schaetzeEinheit z tab u.baum = some E →
    ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ t c s after b, KostenEigentakt ρ t c s after b →
        (kostenGrenzen u.baum).ZustandGut s → (s.lokal c).MassOrdnung →
        KostenEinrichtung u.baum b (s.lokal c) →
        kostenTaktart b = .vorwaertskante →
        ∃ (saved : Nat) (row next : KostenRestZeile) (counts : Nat → Option Nat),
          zustandRestbudget u.baum c s = some (saved + row.wert counts) ∧
          1 ≤ row.fest ∧
          ((zustandRestbudget u.baum c after = some 0) ∨
            (zustandRestbudget u.baum c after = some (saved + next.wert counts) ∧
              next.wert counts + 1 ≤ row.wert counts))

/-- The corrected call row obligation, with the same premise bundle. -/
def rufRestPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile) (E : Nat),
    EndlichAkzeptiertAussage P u tab z → schaetzeEinheit z tab u.baum = some E →
    ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ t c s after b, KostenEigentakt ρ t c s after b →
        (kostenGrenzen u.baum).ZustandGut s → (s.lokal c).MassOrdnung →
        KostenEinrichtung u.baum b (s.lokal c) →
        kostenTaktart b = .ruf →
        ∃ (saved tailVal calleeCost calleeEntry : Nat) (counts : Nat → Option Nat),
          zustandRestbudget u.baum c s = some (saved + tailVal + 1 + calleeCost) ∧
          ((zustandRestbudget u.baum c after = some 0) ∨
            (zustandRestbudget u.baum c after = some (saved + tailVal + calleeEntry) ∧
              calleeEntry ≤ calleeCost))

/-- The unconditional obligations imply the corrected ones: their premise
    bundles are extra information not used by the conclusion. -/
theorem vorwaertsRestPflicht_ausZeilen (zeilen : vorwaertsZeilenPflicht) :
    vorwaertsRestPflicht := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  exact zeilen P u c s after b t ρ tick art

theorem rufRestPflicht_ausZeilen (zeilen : rufZeilenPflicht) : rufRestPflicht := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  exact zeilen P u c s after b t ρ tick art

/-- The pinned forward-edge tick follows from its corrected row obligation by
    the same row arithmetic as in the unconditional reduction. -/
theorem kostenRestVorwaertskante_ausRestPflicht (zeilen : vorwaertsRestPflicht) :
    KostenRestVorwaertskanteAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, row, next, counts, budgetVor, hfest, outcome⟩ :=
    zeilen P u tab z E accepted estimate run t c s after b tick good ordered install art
  have restEq : rest = saved + row.wert counts :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halt | moved
  · refine ⟨0, halt, ?_⟩
    rw [restEq]
    unfold KostenRestZeile.wert
    omega
  · obtain ⟨budgetNach, bound⟩ := moved
    refine ⟨saved + next.wert counts, budgetNach, ?_⟩
    rw [restEq]
    omega

/-- The pinned call tick follows from its corrected row obligation. -/
theorem kostenRestRuf_ausRestPflicht (zeilen : rufRestPflicht) : KostenRestRufAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, tailVal, calleeCost, calleeEntry, counts, budgetVor, outcome⟩ :=
    zeilen P u tab z E accepted estimate run t c s after b tick good ordered install art
  have restEq : rest = saved + tailVal + 1 + calleeCost :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halted | moved
  · refine ⟨0, halted, ?_⟩
    rw [restEq]
    omega
  · obtain ⟨budgetNach, bound⟩ := moved
    refine ⟨saved + tailVal + calleeEntry, budgetNach, ?_⟩
    rw [restEq]
    omega

end Gabbro.Core.Beobachtung
