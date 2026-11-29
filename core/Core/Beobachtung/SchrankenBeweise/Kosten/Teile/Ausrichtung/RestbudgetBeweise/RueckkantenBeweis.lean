module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenLiftOrt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialRest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- No named activation executes a back edge of the loader band or of a
    generated poll band. This is the semantic step left open for the moment. -/
def RueckkantenTaktBenanntAussage : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile) (E : Nat),
    EndlichAkzeptiertAussage P u tab z → schaetzeEinheit z tab u.baum = some E →
    ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
    ∀ t c s after b, KostenEigentakt ρ t c s after b →
      (kostenGrenzen u.baum).ZustandGut s → (s.lokal c).MassOrdnung →
      KostenEinrichtung u.baum b (s.lokal c) →
      kostenTaktart b = .rueckkante →
      ∃ name : Identifier, (s.lokal c).funktion = some name

/-- A halted frame is not active. -/
private theorem halt_nichtAktiv (r : Rahmen) (reason : Abschluss) : ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

/-- A stopped context keeps no executable continuation. -/
private theorem rahmenRestbudget_nichtAktiv {u : Ast.Unit} {r : Rahmen}
    (inactive : ¬ r.Aktiv) : rahmenRestbudget u r = some 0 := by
  unfold rahmenRestbudget
  rw [Rahmen.Aktiv] at inactive
  by_cases stopped : r.stopp = none
  · have returned : r.rueckgabe ≠ none := by
      intro same
      exact inactive ⟨stopped, same⟩
    cases marker : r.rueckgabe with
    | none => exact (returned marker).elim
    | some _ => simp only [stopped, marker, Option.isSome_none, Option.isSome_some,
        Bool.false_or, Bool.true_or, if_true]
  · cases marker : r.stopp with
    | none => exact (stopped marker).elim
    | some _ => simp only [marker, Option.isSome_some, Bool.true_or, if_true]

/-- The residual budget of a back edge is paid by its row pair: the edge row
    reserves one tick more than the target row on the same continuation. -/
theorem kostenRestRueckkante_ausBenannt (benannt : RueckkantenTaktBenanntAussage) :
    KostenRestRueckkanteAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered installed art rest budget
  obtain ⟨spurv, seen⟩ := tick.spur
  obtain ⟨_, namedB, _, _, _, head, active, _, _⟩ := kostenKopf_imTakt tick.erster seen
  have sameB : namedB = b := Option.some.inj (head.symm.trans tick.kopf)
  subst namedB
  obtain ⟨name, owner⟩ := benannt P u tab z E accepted estimate run t c s after b
    tick good ordered installed art
  obtain ⟨depth, saved, current, stackBudget, here, restEq⟩ :=
    zustandRestbudget_ort active budget
  obtain ⟨rows, place, profile, slot, placeOwner, value⟩ := kostenRestAmOrt_zeilenform here
  have placeName : place.name = some name := by
    apply Option.map_injective Subtype.val_injective
    simpa only [owner, Option.map_some] using placeOwner
  have edge : ∃ d, Rueckkantenbefehl d b := by
    cases b <;> try simp only [kostenTaktart, reduceCtorEq] at art
    all_goals first
      | exact ⟨_, Or.inl rfl⟩
      | exact ⟨_, Or.inr ⟨_, rfl⟩⟩
      | cases art
  rcases edge with ⟨d, edge⟩
  have edgeCopy := edge
  have rowAt : rows[(s.lokal c).pc]? = some (some ⟨some name, place.zeile⟩) := by
    rw [slot]
    cases place
    simp only [Option.some.injEq, KostenRestOrt.mk.injEq]
    exact ⟨placeName, trivial⟩
  have transfer : ∀ value, b.uebertrag (s.lokal c) s.regionLive value =
      b.auswerten (s.lokal c) s.regionLive := by
    intro value
    rcases edgeCopy with rfl | ⟨index, rfl⟩ <;> rfl
  have preserve (out : Rahmen) (hout : out = b.auswerten (s.lokal c) s.regionLive)
      (act : out.Aktiv) :
      out.pc = (s.lokal c).pc - d ∧ out.fortsetzungen = (s.lokal c).fortsetzungen ∧
        out.funktion = (s.lokal c).funktion ∧ out.zaehler = (s.lokal c).zaehler := by
    subst out
    rcases edgeCopy with rfl | ⟨index, rfl⟩
    · simp only [Befehl.auswerten]
      exact ⟨trivial, trivial, trivial, trivial⟩
    · cases hread : (s.lokal c).lokale.head?.join.bind alsGanzzahl with
      | none =>
          exfalso
          have haltEq : (Befehl.forNaechster d index).auswerten (s.lokal c) s.regionLive =
              (s.lokal c).halt Abschluss.ungueltigerWert := by
            simp only [Befehl.auswerten, Id.run, pure, hread]
          rw [haltEq] at act
          exact (halt_nichtAktiv (s.lokal c) Abschluss.ungueltigerWert act).elim
      | some current =>
          cases hval : wertIn index (Ganzzahl.pack ⟨current.zahl.wert + 1,
              current.zahl.wert + 1, Zahl.literal (current.zahl.wert + 1)⟩) with
          | none =>
              exfalso
              have haltEq : (Befehl.forNaechster d index).auswerten (s.lokal c) s.regionLive =
                  (s.lokal c).halt Abschluss.ungueltigerWert := by
                simp only [Befehl.auswerten, Id.run, pure, hread, hval]
              rw [haltEq] at act
              exact (halt_nichtAktiv (s.lokal c) Abschluss.ungueltigerWert act).elim
          | some value =>
              simp only [Befehl.auswerten, Id.run, pure, hread, hval]
              exact ⟨trivial, trivial, trivial, trivial⟩
  have outcome := kostenUebertrag_imTakt tick.erster tick.letzter seen tick.kopf transfer
  rcases outcome with halted | moved
  · refine ⟨0, ?_, ?_⟩
    · simpa only [zustandRestbudget] using rahmenRestbudget_nichtAktiv halted
    · rw [restEq]
      have positive := kostenRestAmOrt_ge_eins here
      omega
  · by_cases activeOut : (after.lokal c).Aktiv
    · have moving : Beweglich b := by
        refine ⟨s.lokal c, ?_⟩
        have defaultLive : b.auswerten (s.lokal c) = b.auswerten (s.lokal c) s.regionLive := by
          rcases edgeCopy with rfl | ⟨index, rfl⟩ <;> rfl
        rw [defaultLive, ← moved]
        exact activeOut
      obtain ⟨next, rowEq, bound, target⟩ :=
        (unitRestProfil_supplyOrtNamed profile).2 (s.lokal c).pc d b name place.zeile
          tick.kopf edge moving rowAt
      obtain ⟨pcEq, stackEq, funEq, countEq⟩ := preserve (after.lokal c) moved activeOut
      have targetHere : kostenRestAmOrt u.baum depth ((s.lokal c).pc - d)
          (s.lokal c).funktion (s.lokal c).zaehler = some (next.wert (s.lokal c).zaehler) := by
        unfold kostenRestAmOrt
        simp only [profile, Option.bind_eq_bind, Option.bind_some, target,
          Option.join, id_eq, owner, Option.map_some, if_true]
      refine ⟨saved + next.wert (s.lokal c).zaehler, ?_, ?_⟩
      · rw [zustandRestbudget, rahmenRestbudget]
        rw [Rahmen.Aktiv] at activeOut
        rcases activeOut with ⟨notStopped, notReturned⟩
        simp only [notStopped, notReturned, Option.isSome_none, Bool.false_or, Bool.false_eq_true, if_false]
        rw [pcEq, stackEq, funEq, countEq]
        simp only [stackBudget, targetHere, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      · rw [restEq, ← value, rowEq]
        simp only [KostenRestZeile.zahle_wert]
        omega
    · refine ⟨0, ?_, ?_⟩
      · simpa only [zustandRestbudget] using rahmenRestbudget_nichtAktiv activeOut
      · rw [restEq]
        have positive := kostenRestAmOrt_ge_eins here
        omega

end Gabbro.Core.Beobachtung
