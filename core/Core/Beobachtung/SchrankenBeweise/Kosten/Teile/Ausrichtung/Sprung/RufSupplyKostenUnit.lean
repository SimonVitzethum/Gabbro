/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufSupplyKostenUnit.lean
  Subject:   The estimator-cost supply relation at function, declaration, unit
             body and unit level. Declaration rows use the inner activation
             layer; the two loader rows use the unit's own layer.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufSupplyKostenBau2
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem measurePrologue_keinRuf (measure : Option (Measure scope)) :
    KeinRufbefehl (measurePrologue measure).code := by
  cases measure with
  | none => simpa only [measurePrologue, Fragment.leer] using (KeinRufbefehl.nil : KeinRufbefehl [])
  | some m =>
      simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel]
      exact KeinRufbefehl.append (expr_keinRuf 0 m.expression)
        (keinRuf_einzel (.pruefeMass 0) (by intro art; simp only [kostenTaktart] at art; cases art))

private theorem tabelle_oracleGut (table : KostenTabelle) : oracleGut (rufOracle table) := by
  intro name site value found
  unfold rufOracle at found
  cases lookup : table.lookup name with
  | none => simp only [lookup, Option.map_none, reduceCtorEq] at found
  | some cost =>
      simp only [lookup, Option.map_some, Option.some.injEq] at found
      subst value
      omega

theorem funktionRestProfil_rufSupplyKosten (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) (name : Identifier)
    {rows : List (Option KostenRestZeile)}
    (suffix : List (Option KostenRestOrt))
    (profile : funktionRestProfil inner pc measure body = some rows) :
    RufSupplyKosten ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      (rows.map (Option.map (KostenRestOrt.mk (some name)))) suffix (rufOracle (inner.getD [])) := by
  unfold funktionRestProfil at profile
  cases inner with
  | none =>
      cases profile
      let prolog := (measurePrologue measure).code.length
      let bodyLen := (bracedBlock body).code.length
      refine ⟨by simp only [List.length_map, List.length_append, KostenRestZeile.vor_laenge,
        List.length_replicate, List.length_singleton]; omega, ?_⟩
      intro i b lookup art owner row here
      by_cases inProlog : i < (measurePrologue measure).code.length
      · have lookupAssoc : ((measurePrologue measure).code ++
            ((bracedBlock body).code ++ [Befehl.rueckVoid]))[i]? = some b := by
          simpa only [List.append_assoc] using lookup
        exact ((measurePrologue_keinRuf measure) i b
          ((List.getElem?_append_left inProlog).symm.trans lookupAssoc) art).elim
      · have lower : (measurePrologue measure).code.length ≤ i := Nat.le_of_not_gt inProlog
        have idx : i - (measurePrologue measure).code.length < bodyLen + 1 := by
          have within := (List.getElem?_eq_some_iff.mp lookup).1
          simp only [List.length_append, List.length_singleton] at within
          omega
        have bodySlot : (List.replicate (bodyLen + 1) (none : Option KostenRestZeile))[
            i - (measurePrologue measure).code.length]? = some none := by
          rw [List.getElem?_replicate]
          split <;> simp_all
        simp only [List.map_append, List.map_map, Function.comp_def] at here
        rw [List.getElem?_append_right (by
          simp only [List.length_map, KostenRestZeile.vor_laenge, prolog]
          exact lower)] at here
        simp only [List.length_map, KostenRestZeile.vor_laenge] at here
        rw [List.getElem?_map] at here
        rw [bodySlot] at here
        cases here
  | some table =>
      obtain ⟨bodyCost, hcost, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let oracle := rufOracle table
      let bound := tabelle_oracleGut table
      let returnRow : KostenRestZeile := ⟨1, []⟩
      let prolog := (measurePrologue measure).code.length
      let allRows : KostenRestProfil :=
        (returnRow.zahle bodyCost).vor prolog ++ bodyRows ++ [returnRow]
      let attach : KostenRestZeile → Option KostenRestOrt :=
        fun row => some (KostenRestOrt.mk (some name) row)
      have prologS : RufSupplyKosten (measurePrologue measure).code
          (((returnRow.zahle bodyCost).vor prolog).map attach)
          (bodyRows.map attach ++ ([attach returnRow] ++ suffix)) oracle :=
        RufSupplyKosten.of_keinRuf (by simp only [List.length_map, KostenRestZeile.vor_laenge, prolog])
          (measurePrologue_keinRuf measure)
      have plainBody : RufSupplyKostenPlain (bracedBlock body).code bodyRows [returnRow] oracle :=
        bracedRestProfil_rufSupplyKosten oracle bound (pc + prolog) returnRow body bodyProfile []
      have bodyS : RufSupplyKosten (bracedBlock body).code (bodyRows.map attach)
          ([attach returnRow] ++ suffix) oracle := by
        have lifted := RufSupplyKosten.mapOwner (some name) plainBody
        exact RufSupplyKosten.weakenSuffix (by simpa only [attach, List.append_nil] using lifted)
      have retS : RufSupplyKosten [.rueckVoid] [attach returnRow] suffix oracle :=
        RufSupplyKosten.of_keinRuf rfl
          (keinRuf_einzel .rueckVoid (by intro art; simp only [kostenTaktart] at art; cases art))
      have total := RufSupplyKosten.append (RufSupplyKosten.append prologS bodyS) retS
      have allEq :
          (List.map (Option.map (KostenRestOrt.mk (some name)))
            (List.map some ((returnRow.zahle bodyCost).vor prolog ++ bodyRows ++ [returnRow]))) =
          ((returnRow.zahle bodyCost).vor prolog).map attach ++
            bodyRows.map attach ++ [attach returnRow] := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
          attach, Option.map_some]
      simpa only [allEq, prolog, returnRow, List.append_assoc] using total

/-- Async declarations are not priced by the synchronous call oracle. -/
def KeineAsyncDekl : Decl before after → Prop
  | .asyncFunction _ => False
  | _ => True

def KeineAsyncDeklUnit : UnitBody before after → Prop
  | .done => True
  | .step first rest => KeineAsyncDekl first ∧ KeineAsyncDeklUnit rest

theorem declRestProfil_rufSupplyKosten (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after)
    (suffix : List (Option KostenRestOrt)) {rows : List (Option KostenRestOrt)}
    (clean : KeineAsyncDekl tree)
    (profile : declRestProfil inner pc continuation tree = some rows) :
    RufSupplyKosten (decl tree).code rows suffix (rufOracle (inner.getD [])) := by
  cases htree : tree
  case function fn ordinary params result valid decreases body distinct returns effects =>
      simp only [htree, declRestProfil] at profile
      obtain ⟨functionRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let header := functionInstruction before fn params result decreases.isSome
        (functionCode result decreases body) (declaredEffects effects)
      have headerClean : KeinRufbefehl [header] := by
        apply keinRuf_einzel
        intro art
        simp only [header, kostenTaktart] at art
        cases art
      have headerS : RufSupplyKosten [header] [some (⟨none, continuation.zahle 1⟩ : KostenRestOrt)]
          (functionRows.map (Option.map (KostenRestOrt.mk (some fn))) ++ suffix)
          (rufOracle (inner.getD [])) :=
        RufSupplyKosten.of_keinRuf rfl headerClean
      have bodyS := funktionRestProfil_rufSupplyKosten inner (pc + 1) decreases body fn suffix hfun
      have codeEq : (decl (Decl.function fn ordinary params result valid decreases body
          distinct returns effects)).code = [header] ++
            ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid]) := by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          header, functionCode, List.append_assoc]
      rw [codeEq]
      simpa only [List.cons_append, List.nil_append] using (RufSupplyKosten.append headerS bodyS)
  case asyncFunction a =>
      cases clean
  all_goals
      apply RufSupplyKosten.of_keinRuf
      · simp only [htree, declRestProfil] at profile
        cases profile
        simp only [List.length_map, KostenRestZeile.vor_laenge]
      · simp only [htree, decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
        repeat' first
          | apply KeinRufbefehl.append
          | exact expr_keinRuf _ _
          | exact KeinRufbefehl.nil
          | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)

theorem unitBodyRestProfil_rufSupplyKosten (inner : Option KostenTabelle) (pc : Nat)
    (dispatch : Nat) (tree : UnitBody before after)
    (suffix : List (Option KostenRestOrt)) (clean : KeineAsyncDeklUnit tree)
    {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    RufSupplyKosten (unitBody tree).code rows suffix (rufOracle (inner.getD [])) := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      exact RufSupplyKosten.of_keinRuf rfl (KeinRufbefehl.nil : KeinRufbefehl [])
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have leftS := declRestProfil_rufSupplyKosten inner pc continuation first
        (right ++ suffix) clean.1 hleft
      have rightS := ih (pc + left.length) suffix clean.2 hright
      simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using
        (RufSupplyKosten.append leftS rightS)

theorem unitRestProfil_rufSupplyKosten {u : Ast.Unit} {depth : Nat}
    (clean : KeineAsyncDeklUnit u.2) {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    ∃ table main inner declRows,
      kostenEbene u depth = some table ∧ table.lookup mainName = some main ∧
      (inner = none → depth = 0) ∧
      unitBodyRestProfil inner 0 (1 + main + 1) u.2 = some declRows ∧
      rows = declRows ++ [some (⟨none, ⟨1 + main + 1, []⟩⟩ : KostenRestOrt),
        some (⟨none, ⟨1, []⟩⟩ : KostenRestOrt)] ∧
      RufSupplyKosten (unitBody u.2).code declRows
        ([some (⟨none, ⟨1 + main + 1, []⟩⟩ : KostenRestOrt),
          some (⟨none, ⟨1, []⟩⟩ : KostenRestOrt)]) (rufOracle (inner.getD [])) ∧
      RufSupplyKosten [.starte mainName, .ende]
        [some (⟨none, ⟨1 + main + 1, []⟩⟩ : KostenRestOrt),
          some (⟨none, ⟨1, []⟩⟩ : KostenRestOrt)] [] (rufOracle table) := by
  obtain ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung profile
  refine ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq, ?_, ?_⟩
  · exact unitBodyRestProfil_rufSupplyKosten inner 0 (1 + main + 1) u.2
      [some (⟨none, ⟨1 + main + 1, []⟩⟩ : KostenRestOrt),
        some (⟨none, ⟨1, []⟩⟩ : KostenRestOrt)] clean hdecls
  · refine ⟨rfl, ?_⟩
    intro i b lookup art owner row here
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        simp only [List.getElem?_cons_zero, Option.some.injEq] at here
        have howner : owner = none := congrArg KostenRestOrt.name here.symm
        have hrow : row = (⟨1 + main + 1, []⟩ : KostenRestZeile) :=
          congrArg KostenRestOrt.zeile here.symm
        subst owner
        subst row
        refine ⟨(⟨1, []⟩ : KostenRestZeile), main, mainName, 1 + main, 1, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
        · simp only [KostenRestZeile.zahle]
          congr 1
          omega
        · simp only [rufName]
        · unfold rufOracle
          simp only [hmain, Option.map_some]
        · omega
    | succ i =>
        cases i with
        | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at lookup
            subst b
            simp only [kostenTaktart] at art
            cases art
        | succ i =>
            simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup

end Gabbro.Core.Beobachtung
