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

private theorem rufHalt_kontradiktion {r : Rahmen} {reason : Abschluss} {goal : Prop}
    (active : (r.halt reason).Aktiv) : goal :=
  (rufHalt_aktiv_falsch r reason active).elim

/-- A successful direct call pushes exactly one continuation of the caller and
    moves to the callee; the continuation inherits the caller's counter state. -/
theorem rahmenRuf_fortsetzung (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (active : (r.ruf name args bind).Aktiv) :
    ∃ k : Fortsetzung, (r.ruf name args bind).fortsetzungen = k :: r.fortsetzungen ∧
      k.pc = r.pc + 1 ∧ k.funktion = r.funktion ∧ k.zaehler = r.zaehler := by
  cases hfind : Funktion.finde r.funktionen name with
  | none =>
      apply rufHalt_kontradiktion
      simpa only [Rahmen.ruf, hfind, Id.run] using active
  | some callee =>
      cases hargs : r.rufArgumente 0 args callee.parameter with
      | none =>
          apply rufHalt_kontradiktion
          simpa only [Rahmen.ruf, hfind, hargs, Id.run] using active
      | some vals =>
          cases hbind : bind with
          | none =>
              let kont : Fortsetzung := ⟨r.pc + 1, r.temp, r.lokale, r.zaehler,
                r.obergrenzen, r.funktion, r.mass, none⟩
              by_cases hab : ((kont :: r.fortsetzungen).any
                  (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                  !callee.misstAbstieg)
              · apply rufHalt_kontradiktion
                simpa only [Rahmen.ruf, hfind, hargs, hbind, hab, if_true, Id.run] using active
              · refine ⟨kont, ?_, rfl, rfl, rfl⟩
                simp only [Rahmen.ruf, hfind, hargs, hbind, hab, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, Id.run]
                rfl
          | some target =>
              cases hres : callee.result with
              | none =>
                  apply rufHalt_kontradiktion
                  simpa only [Rahmen.ruf, hfind, hargs, hbind, hres, Id.run] using active
              | some source =>
                  cases hfits : tyFits source target with
                  | false =>
                      apply rufHalt_kontradiktion
                      simpa only [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, Id.run] using active
                  | true =>
                      let kont : Fortsetzung := ⟨r.pc + 1, r.temp, r.lokale, r.zaehler,
                        r.obergrenzen, r.funktion, r.mass, some target⟩
                      by_cases hab : ((kont :: r.fortsetzungen).any
                          (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                          !callee.misstAbstieg)
                      · apply rufHalt_kontradiktion
                        simpa only [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab,
                          if_true, Id.run] using active
                      · refine ⟨kont, ?_, rfl, rfl, rfl⟩
                        simp only [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab,
                          Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run]
                        rfl

/-- A successful loader entry also pushes one continuation of the boot frame. -/
theorem rufFortsetzung_ausWert {b : Befehl} (art : kostenTaktart b = .ruf)
    (r : Rahmen) (live : Nat → Bool) (active : (b.auswerten r live).Aktiv) :
    ∃ k : Fortsetzung, (b.auswerten r live).fortsetzungen = k :: r.fortsetzungen ∧
      k.pc = r.pc + 1 ∧ k.funktion = r.funktion ∧ k.zaehler = r.zaehler := by
  cases b with
  | rufe name args bind =>
      simp only [kostenTaktart] at art
      have callActive : (r.ruf name args bind).Aktiv := by
        simpa only [Befehl.auswerten] using active
      exact rahmenRuf_fortsetzung r name args bind callActive
  | starte name =>
      simp only [kostenTaktart] at art
      cases hn : (r.funktionen.map fun f => f.name.val).Nodup
      · cases h2 : r.funktionen.find? (fun f =>
            !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
        | some f =>
            apply rufHalt_kontradiktion
            simpa only [Befehl.auswerten, hn, h2, Id.run] using active
        | none =>
            cases h3 : (r.funktionen.flatMap Funktion.ruft).find?
                (fun call => !(call.passt r.funktionen)) with
            | some bad =>
                apply rufHalt_kontradiktion
                simpa only [Befehl.auswerten, hn, h2, h3, Id.run] using active
            | none =>
                cases h4 : Funktion.finde r.funktionen name with
                | none =>
                    apply rufHalt_kontradiktion
                    simpa only [Befehl.auswerten, hn, h2, h3, h4, Id.run] using active
                | some target =>
                    cases h5 : r.eintrittArgumente target.parameter with
                    | none =>
                        apply rufHalt_kontradiktion
                        simpa only [Befehl.auswerten, hn, h2, h3, h4, h5, Id.run] using active
                    | some entry =>
                        have callActive : (entry.ruf name target.parameter target.result).Aktiv := by
                          simpa only [Befehl.auswerten, hn, h2, h3, h4, h5, Id.run] using active
                        obtain ⟨k, hk, hkpc, hkfun, hkz⟩ :=
                          rahmenRuf_fortsetzung entry name target.parameter target.result callActive
                        have entryPc : entry.pc = r.pc := by
                          unfold Rahmen.eintrittArgumente at h5
                          split at h5
                          · cases h5; rfl
                          · split at h5
                            · cases h5; rfl
                            · cases h5
                        have entryFort : entry.fortsetzungen = r.fortsetzungen := by
                          unfold Rahmen.eintrittArgumente at h5
                          split at h5
                          · cases h5; rfl
                          · split at h5
                            · cases h5; rfl
                            · cases h5
                        have entryFunktion : entry.funktion = r.funktion := by
                          unfold Rahmen.eintrittArgumente at h5
                          split at h5
                          · cases h5; rfl
                          · split at h5
                            · cases h5; rfl
                            · cases h5
                        have entryZaehler : entry.zaehler = r.zaehler := by
                          unfold Rahmen.eintrittArgumente at h5
                          split at h5
                          · cases h5; rfl
                          · split at h5
                            · cases h5; rfl
                            · cases h5
                        refine ⟨k, ?_, ?_, ?_, ?_⟩
                        · simpa only [Befehl.auswerten, hn, h2, h3, h4, h5, Id.run, hk, entryFort]
                        · rw [hkpc, entryPc]
                        · rw [hkfun, entryFunktion]
                        · rw [hkz, entryZaehler]
      · apply rufHalt_kontradiktion
        simpa only [Befehl.auswerten, hn, Id.run] using active
  | _ => simp only [kostenTaktart] at art; cases art

end Gabbro.Core.Beobachtung
