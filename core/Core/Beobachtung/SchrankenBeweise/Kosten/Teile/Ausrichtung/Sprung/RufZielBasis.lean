/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufZielBasis.lean
  Subject:   Basis facts for a successful call. The reached frame moves to the
             entry address of the resolved function, names it and clears its
             counters. A cost-table entry of a reachable level names a declared
             source function kernel of that name.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufDynamik
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufCalleeOhneMass

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem rufZiel_halt_nichtAktiv (r : Rahmen) (reason : Abschluss) :
    ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

/-- A successful direct call enters the resolved kernel at its entry address. -/
theorem rufe_auswerten_ziel (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (active : (r.ruf name args bind).Aktiv) :
    ∃ callee : Funktion,
      Funktion.finde r.funktionen name = some callee ∧
      (r.ruf name args bind).funktion = some name ∧
      (r.ruf name args bind).pc = callee.adresse ∧
      (r.ruf name args bind).zaehler = fun _slot => none := by
  cases hfind : Funktion.finde r.funktionen name with
  | none =>
      exfalso
      exact rufZiel_halt_nichtAktiv _ _ (by simpa [Rahmen.ruf, hfind] using active)
  | some callee =>
      cases hargs : r.rufArgumente 0 args callee.parameter with
      | none =>
          exfalso
          exact rufZiel_halt_nichtAktiv _ _ (by simpa [Rahmen.ruf, hfind, hargs] using active)
      | some vals =>
          cases hbind : bind with
          | none =>
              by_cases hab :
                  (Option.map Subtype.val r.funktion = some name.val ∨
                    ∃ x ∈ r.fortsetzungen, Option.map Subtype.val x.funktion = some name.val) ∧
                    callee.misstAbstieg = false
              · exfalso
                exact rufZiel_halt_nichtAktiv _ _ (by
                  simpa [Rahmen.ruf, hfind, hargs, hbind, hab] using active)
              · refine ⟨callee, rfl, ?_, ?_, ?_⟩
                · simpa [Rahmen.ruf, hfind, hargs, hbind, hab]
                · simpa [Rahmen.ruf, hfind, hargs, hbind, hab]
                · simpa [Rahmen.ruf, hfind, hargs, hbind, hab]
          | some target =>
              cases hres : callee.result with
              | none =>
                  exfalso
                  exact rufZiel_halt_nichtAktiv _ _ (by
                    simpa [Rahmen.ruf, hfind, hargs, hbind, hres] using active)
              | some source =>
                  cases hfits : tyFits source target with
                  | false =>
                      exfalso
                      exact rufZiel_halt_nichtAktiv _ _ (by
                        simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits] using active)
                  | true =>
                      by_cases hab :
                          (Option.map Subtype.val r.funktion = some name.val ∨
                            ∃ x ∈ r.fortsetzungen, Option.map Subtype.val x.funktion = some name.val) ∧
                            callee.misstAbstieg = false
                      · exfalso
                        exact rufZiel_halt_nichtAktiv _ _ (by
                          simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab] using active)
                      · refine ⟨callee, rfl, ?_, ?_, ?_⟩
                        · simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab]
                        · simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab]
                        · simpa [Rahmen.ruf, hfind, hargs, hbind, hres, hfits, hab]

private theorem eintrittArgumente_funktionen {r : Rahmen} {types : List (Ty .value)}
    {entry : Rahmen} (prepared : r.eintrittArgumente types = some entry) :
    entry.funktionen = r.funktionen := by
  unfold Rahmen.eintrittArgumente at prepared
  by_cases empty : types = []
  · simp only [empty, if_true] at prepared
    cases prepared
    rfl
  · simp only [empty, if_false] at prepared
    by_cases fits : types.all (fun ty => ty == Ty.ownedRegion) &&
        types.length ≤ r.arrivalRegions.length
    · simp only [fits, if_true] at prepared
      cases prepared
      rfl
    · simp only [fits, if_false] at prepared
      cases prepared

/-- A successful loader entry enters the resolved kernel at its entry address. -/
theorem starte_auswerten_ziel (r : Rahmen) (name : Identifier)
    (active : (Befehl.auswerten (Befehl.starte name) r).Aktiv) :
    ∃ callee : Funktion,
      Funktion.finde r.funktionen name = some callee ∧
      (Befehl.auswerten (Befehl.starte name) r).funktion = some name ∧
      (Befehl.auswerten (Befehl.starte name) r).pc = callee.adresse ∧
      (Befehl.auswerten (Befehl.starte name) r).zaehler = fun _slot => none := by
  by_cases hn : (r.funktionen.map fun f => f.name.val).Nodup
  · cases h2 : r.funktionen.find? (fun f =>
        !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some f =>
        exfalso
        exact rufZiel_halt_nichtAktiv _ _ (by
          simpa [Befehl.auswerten, hn, h2] using active)
    | none =>
        cases h3 : (r.funktionen.flatMap Funktion.ruft).find?
            (fun call => !(call.passt r.funktionen)) with
        | some bad =>
            exfalso
            exact rufZiel_halt_nichtAktiv _ _ (by
              simpa [Befehl.auswerten, hn, h2, h3] using active)
        | none =>
            cases h4 : Funktion.finde r.funktionen name with
            | none =>
                exfalso
                exact rufZiel_halt_nichtAktiv _ _ (by
                  simpa [Befehl.auswerten, hn, h2, h3, h4] using active)
            | some target =>
                cases h5 : r.eintrittArgumente target.parameter with
                | none =>
                    exfalso
                    exact rufZiel_halt_nichtAktiv _ _ (by
                      simpa [Befehl.auswerten, hn, h2, h3, h4, h5] using active)
                | some entry =>
                    have entryFunktionen : entry.funktionen = r.funktionen :=
                      eintrittArgumente_funktionen h5
                    have callActive : (entry.ruf name target.parameter target.result).Aktiv := by
                      simpa [Befehl.auswerten, hn, h2, h3, h4, h5] using active
                    obtain ⟨callee, calleeFind, kontFunktion, kontPc, kontZaehler⟩ :=
                      rufe_auswerten_ziel entry name target.parameter target.result callActive
                    have findEntry : Funktion.finde entry.funktionen name = some target := by
                      simpa only [entryFunktionen] using h4
                    have calleeEq : callee = target :=
                      Option.some.inj (calleeFind.symm.trans findEntry)
                    subst callee
                    refine ⟨target, rfl, ?_, ?_, ?_⟩
                    · simpa [Befehl.auswerten, hn, h2, h3, h4, h5, kontFunktion]
                    · simpa [Befehl.auswerten, hn, h2, h3, h4, h5, kontPc]
                    · simpa [Befehl.auswerten, hn, h2, h3, h4, h5, kontZaehler]
  · exfalso
    exact rufZiel_halt_nichtAktiv _ _ (by
      simpa [Befehl.auswerten, hn] using active)

/-- Every active call instruction moves to the entry address of the function it
     resolves, names that function in the reached frame and clears its counters. -/
theorem rufBefehl_auswerten_ziel (b : Befehl) (art : kostenTaktart b = .ruf)
    (r : Rahmen) (live : Nat → Bool) (active : (b.auswerten r live).Aktiv) :
    ∃ (name : Identifier) (callee : Funktion),
      Funktion.finde r.funktionen name = some callee ∧
      (b.auswerten r live).funktion = some name ∧
      (b.auswerten r live).pc = callee.adresse ∧
      (b.auswerten r live).zaehler = fun _slot => none := by
  cases b with
  | rufe name args bind =>
      simp only [kostenTaktart] at art
      have callActive : (r.ruf name args bind).Aktiv := by
        simpa only [Befehl.auswerten] using active
      refine ⟨name, ?_⟩
      simpa only [Befehl.auswerten] using rufe_auswerten_ziel r name args bind callActive
  | starte name =>
      simp only [kostenTaktart] at art
      refine ⟨name, ?_⟩
      simpa only [Befehl.auswerten] using starte_auswerten_ziel r name active
  | _ => simp only [kostenTaktart] at art; cases art

/-- A cost table entry of a reachable level names a declared function kernel. -/
theorem kostenEbene_lookup_findeKern (u : Ast.Unit) {d : Nat} {table : KostenTabelle}
    (computed : kostenEbene u d = some table) {name : Identifier} {cost : Nat}
    (lookup : table.lookup name = some cost) :
    ∃ kern : FunktionsKern, findeKern u.2 name = some kern := by
  have clean : unitHasAsyncLoop u.2 = false := by
    unfold kostenEbene at computed
    dsimp only at computed
    split at computed
    · rename_i hasLoop
      cases computed
    · rename_i h
      exact Bool.eq_false_iff.mpr h
  cases d with
  | zero =>
      have basis : kostenEbene u 0 =
          (funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten)) := by
        unfold kostenEbene
        dsimp only
        simp only [clean, Bool.false_eq_true, if_false]
        rfl
      have tableEq : table =
          (funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten)) :=
        Option.some.inj (by rw [← computed, basis])
      have basisLookup := prologTabelle_lookup u name
      rw [← tableEq] at basisLookup
      have resolved : (findeKern u.2 name).map FunktionsKern.prologKosten = some cost :=
        basisLookup.symm.trans lookup
      cases found : findeKern u.2 name with
      | none => simp only [found, Option.map_none, reduceCtorEq] at resolved
      | some kern => exact ⟨kern, rfl⟩
  | succ n =>
      have levelStep : kostenEbene u (n + 1) =
          (kostenEbene u n).bind (schaetzeAufrufebene (funktionsKerne u.2)) := by
        unfold kostenEbene
        dsimp only
        simp only [clean, Bool.false_eq_true, if_false]
        rw [volleAufrufEbenen_add]
        have oneLayer (inner : KostenTabelle) :
            volleAufrufEbenen (funktionsKerne u.2) 1 inner =
              schaetzeAufrufebene (funktionsKerne u.2) inner := by
          simp only [volleAufrufEbenen]
          cases layer : schaetzeAufrufebene (funktionsKerne u.2) inner <;> rfl
        cases hA : volleAufrufEbenen (funktionsKerne u.2) n
            ((funktionsKerne u.2).map fun entry => (entry.1, entry.2.prologKosten)) with
        | none => rfl
        | some inner => simp only [Option.bind_none, Option.bind_some, oneLayer inner]
      have bound := computed
      rw [levelStep] at bound
      obtain ⟨inner, innerDefined, layerEq⟩ := Option.bind_eq_some_iff.mp bound
      have layer : schaetzeAufrufebene (funktionsKerne u.2) inner = some table := layerEq
      have layerLookup := schaetzeAufrufebene_lookup layer name
      rw [lookup] at layerLookup
      cases found : findeKern u.2 name with
      | none => simp only [found, Option.bind_none, reduceCtorEq] at layerLookup
      | some kern => exact ⟨kern, rfl⟩

/-- The cost oracle of a finite unit prices a name only when it has a source
     kernel. The estimator's success supplies the finite unit. -/
theorem findeKern_aus_schaetzeEinheit {z : Wirkungsklasse → KlassenKostenzeile}
    {tab : KostenTabelle} {u : Ast.Unit} {E : Nat}
    (estimate : schaetzeEinheit z tab u = some E) {d : Nat} {table : KostenTabelle}
    (computed : kostenEbene u d = some table) {name : Identifier} {cost : Nat}
    (lookup : table.lookup name = some cost) :
    ∃ kern : FunktionsKern, findeKern u.2 name = some kern := by
  exact kostenEbene_lookup_findeKern u computed lookup

end Gabbro.Core.Beobachtung
