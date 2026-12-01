module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyFHebung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopTestBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.AsyncSchleife

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A code band without a generated loop instruction needs no row supply. -/
theorem noLoop_of_any_false {code : List Befehl}
    (clean : code.any isLoopInstruction = false) : KeinLoopbefehl code := by
  unfold KeinLoopbefehl
  intro i b lookup
  have mem : b ∈ code := List.mem_of_getElem? lookup
  have notTrue : isLoopInstruction b ≠ true := by
    intro hb
    have hany : code.any isLoopInstruction = true := (List.any_eq_true).2 ⟨b, mem, hb⟩
    rw [hany] at clean
    cases clean
  have hb : isLoopInstruction b = false := Bool.eq_false_iff.mpr notTrue
  cases b <;> simp only [isLoopInstruction] at hb <;> try cases hb <;>
    simp only [kostenTaktart] <;> decide

/-- A band whose lookups stay inside its own places can carry a longer suffix. -/
theorem LoopTestSupplyOrt.leerSuffix {start : Nat} {code : List Befehl}
    {places more : List (Option KostenRestOrt)}
    (supply : LoopTestSupplyOrt start code places []) :
    LoopTestSupplyOrt start code places more := by
  obtain ⟨len, step⟩ := supply
  refine ⟨len, ?_⟩
  intro i b lookup art place here
  obtain ⟨bodyRow, exitRow, cycle, outer, key, bs, bt, es, et, atBody, atExit⟩ :=
    step i b lookup art place here
  have atBodyIdx : i + 1 < places.length := by
    simpa only [List.length_append, List.length_nil, Nat.add_zero] using
      (List.getElem?_eq_some_iff.mp atBody).1
  have atExitIdx : i + kostenTestWeite b < places.length := by
    simpa only [List.length_append, List.length_nil, Nat.add_zero] using
      (List.getElem?_eq_some_iff.mp atExit).1
  refine ⟨bodyRow, exitRow, cycle, outer, key, bs, bt, es, et, ?_, ?_⟩
  · simpa only [List.append_nil, List.getElem?_append_left atBodyIdx] using atBody
  · simpa only [List.append_nil, List.getElem?_append_left atExitIdx] using atExit

/-- Each declaration supplies the loop tests it emits. A loop-free async poll
    body behaves like any other straight-line declaration band. -/
theorem declRestProfil_supplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after)
    {rows : List (Option KostenRestOrt)}
    (profile : declRestProfil inner pc continuation tree = some rows)
    (clean : declHasAsyncLoop tree = false) :
    LoopTestSupplyOrt pc (decl tree).code rows [] := by
  cases htree : tree with
  | function fn ordinary params result valid decreases body distinct returns effects _ =>
      simp only [htree, declRestProfil] at profile
      obtain ⟨functionRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let header := functionInstruction before fn params result decreases.isSome
        (functionCode result decreases body) (declaredEffects effects)
      have headerSupply : LoopTestSupplyOrt pc [header]
          [some ⟨none, continuation.zahle 1⟩]
          (functionRows.map (fun row => row.map (KostenRestOrt.mk (some fn))) ++
            ([] : List (Option KostenRestOrt))) := by
        apply LoopTestSupplyOrt.of_keinLoop
        · rfl
        · intro i b lookup
          cases i with
          | zero =>
              cases Option.some.inj lookup
              simp only [header, functionInstruction, Fragment.functionHeader, kostenTaktart]; decide
          | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup
      have bodySupply := funktionRestProfil_supplyOrt inner (pc + 1) decreases body fn hfun
      have total := LoopTestSupplyOrt.append (start := pc) (code := [header])
        (tail := ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid]))
        (places := [some ⟨none, continuation.zahle 1⟩])
        (tailPlaces := functionRows.map (fun row => row.map (KostenRestOrt.mk (some fn))))
        (suffix := ([] : List (Option KostenRestOrt))) headerSupply bodySupply
      simpa [htree, decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        header, functionCode, Function.comp_def, List.map_append, Option.map_map, List.append_assoc] using total
  | constant name _ written _ value _ _ =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simpa only [htree, decl, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code] using KeinLoopbefehl.append (expr_keinLoop value 0)
          (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart]; decide)
            (by simp only [kostenTaktart]; decide))
  | record _ name members _ _ =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simpa only [htree, decl, Fragment.mitScope_code, Fragment.einzel, tableInstruction] using
          (keinLoop_singletonF (b := .definiereRecord name.val (recordLabels members) (recordTypes members))
            _ rfl (by simp only [kostenTaktart]; decide)
            (by simp only [kostenTaktart]; decide))
  | tagged _ _ first tail _ _ =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simpa only [htree, decl, Fragment.mitScope_code, Fragment.einzel, tableInstruction] using
          (keinLoop_singletonF (b := .definiereVariante _ (variantLabels (first :: tail)) (variantPayloads (first :: tail)))
            _ rfl (by simp only [kostenTaktart]; decide)
            (by simp only [kostenTaktart]; decide))
  | table item =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simpa only [htree, decl, Fragment.mitScope_code, Fragment.einzel, tableInstruction] using
          (keinLoop_singletonF (b := tableInstruction item)
            _ rfl (by simp only [tableInstruction, kostenTaktart]; decide)
            (by simp only [tableInstruction, kostenTaktart]; decide))
  | effectGroup item =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simpa only [htree, decl, Fragment.mitScope_code, Fragment.einzel, tableInstruction] using
          (keinLoop_singletonF (b := .definiereEffektgruppe item.resolved)
            _ rfl (by simp only [kostenTaktart]; decide)
            (by simp only [kostenTaktart]; decide))
  | environment name abi row _ =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simpa only [htree, decl, Fragment.mitScope_code, Fragment.einzel, tableInstruction] using
          (keinLoop_singletonF (b := .waehleUmgebung name abi row)
            _ rfl (by simp only [kostenTaktart]; decide)
            (by simp only [kostenTaktart]; decide))
  | asyncFunction a =>
      simp only [htree, declRestProfil] at profile
      cases profile
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [List.length_map, KostenRestZeile.vor_laenge]
      · apply noLoop_of_any_false
        simpa only [htree, declHasAsyncLoop] using clean

theorem unitBodyRestProfil_supplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (dispatch : Nat) (tree : UnitBody before after) {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows)
    (clean : unitHasAsyncLoop tree = false) :
    LoopTestSupplyOrt pc (unitBody tree).code rows [] := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      exact LoopTestSupplyOrt.of_keinLoop rfl KeinLoopbefehl.nil
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have both := unitHasAsyncLoop_step_false first rest clean
      have leftS : LoopTestSupplyOrt pc (decl first).code left [] :=
        declRestProfil_supplyOrt inner pc continuation first hleft both.1
      have leftS' : LoopTestSupplyOrt pc (decl first).code left (right ++ []) := leftS.leerSuffix
      have rightS0 : LoopTestSupplyOrt (pc + left.length) (unitBody rest).code right [] :=
        ih (pc + left.length) (rows := right) hright both.2
      have rightS : LoopTestSupplyOrt (pc + (decl first).code.length) (unitBody rest).code right [] := by
        simpa only [leftS.1] using rightS0
      simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using
        (LoopTestSupplyOrt.append (start := pc) leftS' rightS)

theorem unitRestProfil_supplyOrt {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    LoopTestSupplyOrt 0 (programm u).code rows [] := by
  obtain ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung profile
  subst rows
  have clean : unitHasAsyncLoop u.2 = false := by
    have probed := htable
    unfold kostenEbene at probed
    dsimp only at probed
    split at probed
    · rename_i hasLoop
      cases probed
    · rename_i h
      exact Bool.eq_false_iff.mpr h
  have declS : LoopTestSupplyOrt 0 (unitBody u.2).code declRows [] :=
    unitBodyRestProfil_supplyOrt inner 0 (1 + main + 1) u.2 hdecls clean
  have tailS : LoopTestSupplyOrt (0 + (unitBody u.2).code.length) [.starte mainName, .ende]
      [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] [] := by
    apply LoopTestSupplyOrt.of_keinLoop
    · rfl
    · intro i b lookup
      cases i with
      | zero =>
          cases Option.some.inj lookup
          simp only [kostenTaktart]; decide
      | succ i =>
          cases i with
          | zero =>
              cases Option.some.inj lookup
              simp only [kostenTaktart]; decide
          | succ i =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
                List.getElem?_nil] at lookup
              cases lookup
  have declS' : LoopTestSupplyOrt 0 (unitBody u.2).code declRows
      [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := declS.leerSuffix
  have total := LoopTestSupplyOrt.append (start := 0) declS' tailS
  simpa [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    List.append_assoc] using total

theorem SchleifenTestSupplyAussage_beweis : SchleifenTestSupplyAussage := by
  intro u depth rows profile
  exact (unitRestProfil_supplyOrt profile).alsF

theorem kostenRestSchleifenTest_beweis : KostenRestSchleifenTestAussage :=
  kostenRestSchleifenTest_ausSupply SchleifenTestSupplyAussage_beweis

/-- The exclusion is not vacuous: a unit without an async loop keeps its profile. -/
theorem AsyncSchleifeAusschluss_erfuellbar :
    ∃ u : Ast.Unit, unitHasAsyncLoop u.2 = false ∧
      ∃ rows, unitRestProfil u 1 = some rows := by
  let u : Ast.Unit := ⟨[], .step
    (.function mainName mainName_direct [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces .done)
      List.nodup_nil (fun h => nomatch h) none)
    .done⟩
  refine ⟨u, rfl, ?_⟩
  exact ⟨_, rfl⟩

end Gabbro.Core.Beobachtung
