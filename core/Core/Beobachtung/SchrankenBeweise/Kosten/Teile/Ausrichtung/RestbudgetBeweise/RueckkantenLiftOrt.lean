module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenSupply

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A straight-line band needs no row pair, whatever its owners are. -/
theorem BackPairSupplyOrtNamed.of_keinBack {code : List Befehl} {places : List (Option KostenRestOrt)}
    (len : places.length = code.length) (clean : KeinBackbefehl code) :
    BackPairSupplyOrtNamed code places := by
  refine ⟨len, ?_⟩
  intro i d b owner row lookup edge moving here
  exact (clean i d b lookup edge moving).elim

/-- A band whose every slot is nameless needs no pair: no named frame can read it. -/
theorem BackPairSupplyOrtNamed.keinNamed {code : List Befehl} {places : List (Option KostenRestOrt)}
    (len : places.length = code.length)
    (allNameless : ∀ i, i < places.length → ∃ row, places[i]? = some (some ⟨none, row⟩)) :
    BackPairSupplyOrtNamed code places := by
  refine ⟨len, ?_⟩
  intro i d b owner row lookup edge moving here
  have inside := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨namelessRow, slot⟩ := allNameless i inside
  rw [slot] at here
  injection here with hname
  cases hname

theorem declRestProfil_supplyOrtNamed (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after) {rows : List (Option KostenRestOrt)}
    (profile : declRestProfil inner pc continuation tree = some rows) :
    BackPairSupplyOrtNamed (decl tree).code rows := by
  cases htree : tree
  case function fn ordinary params result valid decreases body distinct returns effects vertrag =>
      simp only [htree, declRestProfil] at profile
      obtain ⟨functionRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let header := functionInstruction before fn params result decreases.isSome
        (functionCode result decreases body) (declaredEffects effects)
      have headerClean : KeinBackbefehl [header] := by
        apply KeinBackbefehl.einzel
        intro d h
        simp only [header, functionInstruction, Fragment.functionHeader, Rueckkantenbefehl,
          reduceCtorEq, false_or, exists_false] at h
      have headerS : BackPairSupplyOrtNamed [header]
          [some ⟨none, continuation.zahle 1⟩] :=
        BackPairSupplyOrtNamed.of_keinBack rfl headerClean
      have bodyS : BackPairSupplyOrtNamed
          ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid])
          (functionRows.map (fun row => row.map (KostenRestOrt.mk (some fn)))) := by
        exact funktionRestProfil_supplyOrtNamed inner (pc + 1) decreases body fn hfun
      have codeEq : (decl (Decl.function fn ordinary params result valid decreases body
          distinct returns effects vertrag)).code = [header] ++
            ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid]) := by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          functionCode, header, List.append_assoc]
      rw [codeEq]
      simpa [List.map_append, Function.comp_def] using
        (BackPairSupplyOrtNamed.append headerS bodyS)
  all_goals
    simp only [htree, declRestProfil] at profile
    cases profile
    apply BackPairSupplyOrtNamed.keinNamed
    · simp only [List.length_map, KostenRestZeile.vor_laenge]
    · intro i inside
      refine ⟨continuation.zahle ((decl tree).code.length - i), ?_⟩
      rw [List.getElem?_map, KostenRestZeile.vor_an _ _ _ (by
        simpa only [htree, List.length_map, KostenRestZeile.vor_laenge] using inside)]
      simp only [Option.map_some]
      rw [htree]

theorem unitBodyRestProfil_supplyOrtNamed (inner : Option KostenTabelle) (pc : Nat)
    (dispatch : Nat) (tree : UnitBody before after) {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    BackPairSupplyOrtNamed (unitBody tree).code rows := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      exact BackPairSupplyOrtNamed.nil
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have leftS : BackPairSupplyOrtNamed (decl first).code left :=
        declRestProfil_supplyOrtNamed inner pc continuation first hleft
      have rightS : BackPairSupplyOrtNamed (unitBody rest).code right :=
        ih (pc + left.length) (rows := right) hright
      simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using
        (BackPairSupplyOrtNamed.append leftS rightS)

theorem unitRestProfil_supplyOrtNamed {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    BackPairSupplyOrtNamed (programm u).code rows := by
  obtain ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung profile
  subst rows
  have declS : BackPairSupplyOrtNamed (unitBody u.2).code declRows :=
    unitBodyRestProfil_supplyOrtNamed inner 0 (1 + main + 1) u.2 hdecls
  have tailS : BackPairSupplyOrtNamed [.starte mainName, .ende]
      [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := by
    apply BackPairSupplyOrtNamed.keinNamed
    · rfl
    · intro i inside
      cases i with
      | zero => exact ⟨⟨1 + main + 1, []⟩, rfl⟩
      | succ i =>
          cases i with
          | zero => exact ⟨⟨1, []⟩, rfl⟩
          | succ i => simp at inside
  simpa [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    List.append_assoc] using (BackPairSupplyOrtNamed.append declS tailS)

end Gabbro.Core.Beobachtung
