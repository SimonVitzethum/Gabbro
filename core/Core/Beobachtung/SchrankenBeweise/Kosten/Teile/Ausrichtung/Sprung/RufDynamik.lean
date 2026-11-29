module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RufProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.VorwaertsRestDynamik

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A stopped frame keeps no executable continuation and no residual budget. -/
private theorem rufRahmen_nichtAktiv {u : Ast.Unit} {r : Rahmen} (inactive : ¬ r.Aktiv) :
    rahmenRestbudget u r = some 0 := by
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

private theorem rufHalt_aktiv_falsch (r : Rahmen) (reason : Abschluss) :
    ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

/-- A successful direct call pushes exactly one continuation of the caller and
    moves to the callee; the continuation inherits the caller's counter state. -/
theorem rahmenRuf_fortsetzung (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (active : (r.ruf name args bind).Aktiv) :
    ∃ k : Fortsetzung, (r.ruf name args bind).fortsetzungen = k :: r.fortsetzungen ∧
      k.pc = r.pc + 1 ∧ k.funktion = r.funktion ∧ k.zaehler = r.zaehler := by
  cases hfind : Funktion.finde r.funktionen name with
  | none =>
      exfalso
      exact rufHalt_aktiv_falsch _ _ (by simpa [Rahmen.ruf, hfind] using active)
  | some callee =>
      cases hargs : r.rufArgumente 0 args callee.parameter with
      | none =>
          exfalso
          exact rufHalt_aktiv_falsch _ _ (by simpa [Rahmen.ruf, hfind, hargs] using active)
      | some vals =>
          cases hbind : bind with
          | none =>
              let kont : Fortsetzung := ⟨r.pc + 1, r.temp, r.lokale, r.zaehler,
                r.obergrenzen, r.funktion, r.mass, none⟩
              by_cases hab :
                  (Option.map Subtype.val r.funktion = some name.val ∨
                    ∃ x ∈ r.fortsetzungen, Option.map Subtype.val x.funktion = some name.val) ∧
                    callee.misstAbstieg = false
              · exfalso
                exact rufHalt_aktiv_falsch _ _ (by
                  simpa [Rahmen.ruf, hfind, hargs, hbind, hab] using active)
              · refine ⟨kont, ?_, rfl, rfl, rfl⟩
                simpa [Rahmen.ruf, hfind, hargs, hbind, kont, hab]
          | some target =>
              cases hres : callee.result with
              | none =>
                  exfalso
                  exact rufHalt_aktiv_falsch _ _ (by
                    simpa [Rahmen.ruf, hfind, hargs, hbind, hres] using active)
              | some source =>
                  cases hfits : tyFits source target with
                  | false =>
                      exfalso
                      exact rufHalt_aktiv_falsch _ _ (by
                        simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits] using active)
                  | true =>
                      let kont : Fortsetzung := ⟨r.pc + 1, r.temp, r.lokale, r.zaehler,
                        r.obergrenzen, r.funktion, r.mass, some target⟩
                      by_cases hab :
                          (Option.map Subtype.val r.funktion = some name.val ∨
                            ∃ x ∈ r.fortsetzungen, Option.map Subtype.val x.funktion = some name.val) ∧
                            callee.misstAbstieg = false
                      · exfalso
                        exact rufHalt_aktiv_falsch _ _ (by
                          simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab] using active)
                      · refine ⟨kont, ?_, rfl, rfl, rfl⟩
                        simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, kont, hab]

/-- A successful loader entry also pushes one continuation of the boot frame. -/
theorem rufFortsetzung_ausWert {b : Befehl} (art : kostenTaktart b = .ruf)
    (r : Rahmen) (live : Nat → Bool) (active : (b.auswerten r live).Aktiv) :
    ∃ k : Fortsetzung, (b.auswerten r live).fortsetzungen = k :: r.fortsetzungen ∧
      k.pc = r.pc + 1 ∧ k.funktion = r.funktion ∧ k.zaehler = r.zaehler := by
  cases b with
  | rufe name args bind =>
      simp only [kostenTaktart] at art
      have callActive : (r.ruf name args bind).Aktiv := by
        simpa [Befehl.auswerten] using active
      exact rahmenRuf_fortsetzung r name args bind callActive
  | starte name =>
      simp only [kostenTaktart] at art
      by_cases hn : (r.funktionen.map fun f => f.name.val).Nodup
      · cases h2 : r.funktionen.find? (fun f =>
            !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
        | some f =>
            exfalso
            exact rufHalt_aktiv_falsch _ _ (by
              simpa [Befehl.auswerten, hn, h2] using active)
        | none =>
            cases h3 : (r.funktionen.flatMap Funktion.ruft).find?
                (fun call => !(call.passt r.funktionen)) with
            | some bad =>
                exfalso
                exact rufHalt_aktiv_falsch _ _ (by
                  simpa [Befehl.auswerten, hn, h2, h3] using active)
            | none =>
                cases h4 : Funktion.finde r.funktionen name with
                | none =>
                    exfalso
                    exact rufHalt_aktiv_falsch _ _ (by
                      simpa [Befehl.auswerten, hn, h2, h3, h4] using active)
                | some target =>
                    cases h5 : r.eintrittArgumente target.parameter with
                    | none =>
                        exfalso
                        exact rufHalt_aktiv_falsch _ _ (by
                          simpa [Befehl.auswerten, hn, h2, h3, h4, h5] using active)
                    | some entry =>
                        have callActive : (entry.ruf name target.parameter target.result).Aktiv := by
                          simpa [Befehl.auswerten, hn, h2, h3, h4, h5] using active
                        obtain ⟨k, hk, hkpc, hkfun, hkz⟩ :=
                          rahmenRuf_fortsetzung entry name target.parameter target.result callActive
                        have entryFacts : entry.pc = r.pc ∧
                            entry.fortsetzungen = r.fortsetzungen ∧
                            entry.funktion = r.funktion ∧ entry.zaehler = r.zaehler := by
                          unfold Rahmen.eintrittArgumente at h5
                          split at h5
                          · cases h5
                            simp
                          · split at h5
                            · cases h5
                              simp
                            · cases h5
                        obtain ⟨entryPc, entryFort, entryFunktion, entryZaehler⟩ := entryFacts
                        refine ⟨k, ?_, ?_, ?_, ?_⟩
                        · simpa [Befehl.auswerten, hn, h2, h3, h4, h5, hk, entryFort]
                        · rw [hkpc, entryPc]
                        · rw [hkfun, entryFunktion]
                        · rw [hkz, entryZaehler]
      · exfalso
        exact rufHalt_aktiv_falsch _ _ (by
          simpa [Befehl.auswerten, hn] using active)
  | _ => simp only [kostenTaktart] at art; cases art

end Gabbro.Core.Beobachtung
