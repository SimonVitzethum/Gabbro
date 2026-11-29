module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyFBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopTestBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.SchleifenPassGrenze
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A named band with no continuation supplies the functional form indexed by
    absolute positions. -/
theorem LoopTestSupplyOrt.alsF {start : Nat} {code : List Befehl}
    {places : List (Option KostenRestOrt)}
    (supply : LoopTestSupplyOrt start code places []) :
    LoopTestSupplyF start code (fun i => places[i]?.join) := by
  obtain ⟨len, step⟩ := supply
  intro i b lookup art place here
  have here' : places[i]? = some (some place) := by
    cases hslot : places[i]? with
    | none => simp only [hslot, Option.join] at here; cases here
    | some slot =>
        cases slot with
        | none => simp only [hslot, Option.join] at here; cases here
        | some p =>
            have hp : some p = some place := by simpa only [hslot, Option.join, Option.bind_some, id_eq] using here
            cases hp
            simpa only [hslot]
  obtain ⟨bodyRow, exitRow, cycle, outer, key, bodyShape, bodyTicks, exitShape,
    exitTicks, atBody, atExit⟩ := step i b lookup art place here'
  refine ⟨bodyRow, exitRow, cycle, outer, key, bodyShape, bodyTicks, exitShape,
    exitTicks, ?_, ?_⟩
  · have atBody' : places[i + 1]? = some (some ⟨place.name, bodyRow⟩) := by
      simpa only [List.append_nil] using atBody
    simpa only [atBody', Option.join_some]
  · have atExit' : places[i + kostenTestWeite b]? = some (some ⟨place.name, exitRow⟩) := by
      simpa only [List.append_nil] using atExit
    simpa only [atExit', Option.join_some]

/-- The measure prologue contains no loop instruction. -/
private theorem keinLoopPrologue (measure : Option (Measure scope)) :
    KeinLoopbefehl (measurePrologue measure).code := by
  cases measure with
  | none => simpa only [measurePrologue, Fragment.leer] using
      (KeinLoopbefehl.nil : KeinLoopbefehl [])
  | some m =>
      simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel]
      exact KeinLoopbefehl.append (expr_keinLoop m.expression 0)
        (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart]; decide)
          (by simp only [kostenTaktart]; decide))

/-- A function body that is disabled at this depth owns no row, so its emitted
    loop tests impose no supply obligation. -/
private theorem funktionBodyLeerSupply (pc : Nat) (measure : Option (Measure scope))
    (body : BracedBlock result scope) (name : Identifier) :
    LoopTestSupplyOrt pc
      ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      ((((⟨0, []⟩ : KostenRestZeile).vor (measurePrologue measure).code.length).map some ++
        List.replicate ((bracedBlock body).code.length + 1) (none : Option KostenRestZeile)).map
          (fun row => row.map (KostenRestOrt.mk (some name)))) [] := by
  refine ⟨by simp only [List.length_map, KostenRestZeile.vor_laenge, List.length_append,
      List.length_replicate, List.length_singleton]; omega, ?_⟩
  intro i b lookup art place here
  simp only [List.append_assoc] at lookup
  by_cases inside : i < (measurePrologue measure).code.length
  · have inProlog : (measurePrologue measure).code[i]? = some b := by
      rw [List.getElem?_append_left inside] at lookup
      exact lookup
    exact False.elim ((keinLoopPrologue measure i b inProlog).2 art)
  · by_cases inBody : i < (measurePrologue measure).code.length + (bracedBlock body).code.length
    · have within := (List.getElem?_eq_some_iff.mp lookup).1
      have idxBound : i - (measurePrologue measure).code.length <
          (bracedBlock body).code.length + 1 := by omega
      simp only [List.map_append] at here
      have prologPlacesLen :
          (List.map (fun row => Option.map (KostenRestOrt.mk (some name)) row)
            (List.map some ((⟨0, []⟩ : KostenRestZeile).vor
              (measurePrologue measure).code.length))).length =
            (measurePrologue measure).code.length := by
        simp only [List.length_map, KostenRestZeile.vor_laenge]
      rw [List.getElem?_append_right (by rw [prologPlacesLen]; omega)] at here
      rw [List.getElem?_map] at here
      rw [prologPlacesLen] at here
      simp only [List.getElem?_replicate, if_pos idxBound, Option.map_some, Option.map_none] at here
      cases here
    · have within := (List.getElem?_eq_some_iff.mp lookup).1
      simp only [List.length_append, List.length_singleton] at within
      have atRet : i - (measurePrologue measure).code.length =
          (bracedBlock body).code.length := by omega
      rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at lookup
      rw [atRet] at lookup
      rw [List.getElem?_append_right (Nat.le_refl _)] at lookup
      have bEq : b = .rueckVoid :=
        (Option.some.inj (by simpa only [List.getElem?_cons_zero, Nat.sub_self] using lookup)).symm
      subst b
      exact False.elim ((by decide : kostenTaktart (.rueckVoid : Befehl) ≠ .schleifenTest) art)

/-- The profile of one function supplies the static rows at every emitted loop
    test. At depth zero the body owns no row and the obligation is vacuous. -/
theorem funktionRestProfil_supplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) (name : Identifier)
    {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc measure body = some rows) :
    LoopTestSupplyOrt pc ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      (rows.map (fun row => row.map (KostenRestOrt.mk (some name)))) [] := by
  unfold funktionRestProfil at profile
  cases inner with
  | none =>
      cases profile
      simpa only [KostenRestZeile.zahle, Nat.zero_add] using
        (funktionBodyLeerSupply pc measure body name)
  | some table =>
      dsimp only at profile
      obtain ⟨bodyCost, hcost, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let oracle := fun callee site => (table.lookup callee).map (site + ·)
      let oracleBound : oracleGut oracle := tabelle_oracleGut table
      let returnRow : KostenRestZeile := ⟨1, []⟩
      let prologRows := ((returnRow.zahle bodyCost).vor (measurePrologue measure).code.length)
      let prologPlaces := prologRows.map (fun row => some (KostenRestOrt.mk (some name) row))
      have prolog : LoopTestSupplyOrt pc (measurePrologue measure).code prologPlaces
          (bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row)) ++
            [some (KostenRestOrt.mk (some name) returnRow)]) := by
        apply LoopTestSupplyOrt.of_keinLoop
        · simp only [prologPlaces, prologRows, List.length_map, KostenRestZeile.vor_laenge]
        · intro i b lookup
          have inProlog : (measurePrologue measure).code[i]? = some b := lookup
          exact keinLoopPrologue measure i b inProlog
      have prologLen : prologRows.length = (measurePrologue measure).code.length := by
        simp only [prologRows, KostenRestZeile.vor_laenge]
      have bodyProfile' : bracedRestProfil oracle (pc + prologRows.length) returnRow body =
          some bodyRows := by
        simpa only [oracle, returnRow, prologLen] using bodyProfile
      have bodySupply : LoopTestSupplyOrt (pc + prologRows.length) (bracedBlock body).code
          (bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row)))
          ([some (KostenRestOrt.mk (some name) returnRow)]) := by
        have inner := bracedRestProfil_supplyF oracle oracleBound (some name) body
          (pc + prologRows.length) returnRow (rows := bodyRows)
          (suffix := [some (KostenRestOrt.mk (some name) returnRow)]) bodyProfile' (by simp only [List.getElem?_cons_zero])
        simpa only [returnRow] using inner
      rw [prologLen] at bodySupply
      have bodyLen : bodyRows.length = (bracedBlock body).code.length := by
        exact bracedRestProfil_laenge oracle (pc + prologRows.length) returnRow body bodyProfile'
      have seamLen : prologRows.length + bodyRows.length =
          (measurePrologue measure).code.length + (bracedBlock body).code.length := by omega
      have ret : LoopTestSupplyOrt (pc + prologRows.length + bodyRows.length) [.rueckVoid]
          [some (KostenRestOrt.mk (some name) returnRow)] [] := by
        apply LoopTestSupplyOrt.of_keinLoop
        · rfl
        · intro i b lookup
          cases i with
          | zero =>
              cases Option.some.inj lookup
              simp only [kostenTaktart]; decide
          | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup
      have ret' : LoopTestSupplyOrt
          (pc + ((measurePrologue measure).code ++ (bracedBlock body).code).length)
          [.rueckVoid] [some (KostenRestOrt.mk (some name) returnRow)] [] := by
        simpa only [List.length_append, Nat.add_assoc, seamLen] using ret
      have m1 := LoopTestSupplyOrt.append (tailPlaces :=
        bodyRows.map (fun row => some (KostenRestOrt.mk (some name) row))) prolog bodySupply
      have total := LoopTestSupplyOrt.append
        (tailPlaces := [some (KostenRestOrt.mk (some name) returnRow)]) m1 ret' 
      simpa [List.map_append, Option.map_map, Function.comp_def, List.append_assoc,
        prologRows, prologPlaces, returnRow, Nat.add_assoc] using total



end Gabbro.Core.Beobachtung
