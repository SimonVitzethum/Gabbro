/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufSupplyKostenUnit.lean
  Subject:   The estimator-cost supply relation at function, declaration, unit
             body and unit level. Declaration rows use the inner activation
             layer; the two loader rows use the unit's own layer.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufSupplyKostenBau2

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

private theorem tabelle_oracleGut (table : KostenTabelle) :
    oracleGut (rufOracle table) := by
  intro name site value found
  unfold rufOracle at found
  cases lookup : table.lookup name with
  | none => simp only [lookup, Option.map_none, reduceCtorEq] at found
  | some cost =>
      simp only [lookup, Option.map_some, Option.some.injEq] at found
      subst value
      omega

theorem funktionRestProfil_rufSupplyKosten (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope)
    {rows : KostenRestProfil}
    (profile : funktionRestProfil inner pc measure body = some rows) :
    RufSupplyKosten ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      rows [] (rufOracle inner.getD []) := by
  unfold funktionRestProfil at profile
  cases inner with
  | none =>
      cases profile
      let prolog := (measurePrologue measure).code.length
      let bodyLen := (bracedBlock body).code.length
      refine ⟨by simp only [List.length_append, KostenRestZeile.vor_laenge,
        List.length_replicate, List.length_singleton]; omega, ?_⟩
      intro i b lookup art row hrow
      by_cases inProlog : i < (measurePrologue measure).code.length
      · exact ((measurePrologue_keinRuf measure) i b
          ((List.getElem?_append_left inProlog).symm.trans lookup) art).elim
      · have lower : (measurePrologue measure).code.length ≤ i := Nat.le_of_not_gt inProlog
        have within := (List.getElem?_eq_some_iff.mp lookup).1
        have codeLen : ((measurePrologue measure).code ++ (bracedBlock body).code ++ [Befehl.rueckVoid]).length =
            (measurePrologue measure).code.length + bodyLen + 1 := by
          simp only [List.length_append, List.length_singleton]
        have withinNum : i < (measurePrologue measure).code.length + bodyLen + 1 := by
          simpa only [codeLen] using within
        have idx : i - (measurePrologue measure).code.length < bodyLen + 1 := by omega
        have bodySlot : ((List.replicate (bodyLen + 1) none)[i - (measurePrologue measure).code.length]?) = some none := by
          rw [List.getElem?_replicate]
          split <;> simp_all
        have hrowNone : rows[i]? = none := by
          simp only [List.getElem?_append_right lower] at hrow
          simp only [KostenRestZeile.vor_laenge] at hrow
          rw [bodySlot] at hrow
          exact hrow
        simp only [hrowNone, reduceCtorEq] at hrow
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
      have prologS : RufSupplyKosten (measurePrologue measure).code
          ((returnRow.zahle bodyCost).vor prolog) (bodyRows ++ [returnRow]) oracle :=
        RufSupplyKosten.of_keinRuf (by simp only [KostenRestZeile.vor_laenge])
          (measurePrologue_keinRuf measure)
      have bodyS : RufSupplyKosten (bracedBlock body).code bodyRows [returnRow] oracle :=
        bracedRestProfil_rufSupplyKosten oracle bound (pc + prolog) returnRow body bodyProfile []
      have retS : RufSupplyKosten [.rueckVoid] [returnRow] [] oracle :=
        RufSupplyKosten.of_keinRuf rfl
          (keinRuf_einzel .rueckVoid (by intro art; simp only [kostenTaktart] at art; cases art))
      have total := RufSupplyKosten.append (RufSupplyKosten.append prologS bodyS) retS
      have allEq : allRows = (returnRow.zahle bodyCost).vor prolog ++ bodyRows ++ [returnRow] := rfl
      simpa only [allEq, Option.getD_some, List.append_assoc] using total

private theorem declNichtFunktion_keinRuf (d : Decl before after)
    (no : (match d with | .function .. => False | _ => True)) :
    KeinRufbefehl (decl d).code := by
  cases d with
  | function .. => cases no
  | constant name ordinary written valid value staticValue fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinRufbefehl.append (expr_keinRuf 0 value) (keinRuf_einzel _
        (by intro art; simp only [kostenTaktart] at art; cases art))
  | record .. | tagged .. | table .. | effectGroup .. | environment .. =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)
  | asyncFunction a =>
      simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, asyncPollBody,
        functionCode, measurePrologue, Fragment.leer, Fragment.anhaengen, Fragment.einzel,
        List.nil_append, List.append_assoc, List.cons_append]
      repeat' first
        | apply KeinRufbefehl.append
        | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)
        | exact expr_keinRuf _ _

theorem declRestProfil_rufSupplyKosten (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after) {rows : KostenRestProfil}
    (profile : declRestProfil inner pc continuation tree = some rows) :
    RufSupplyKosten (decl tree).code rows [] (rufOracle inner.getD []) := by
  cases tree with
  | function fn ordinary params result valid decreases body distinct returns effects =>
      simp only [declRestProfil] at profile
      obtain ⟨functionRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let header := functionInstruction before fn params result decreases.isSome
        (functionCode result decreases body) (declaredEffects effects)
      have headerClean : KeinRufbefehl [header] := by
        apply keinRuf_einzel
        intro art
        simp only [header, kostenTaktart] at art
        cases art
      have headerS : RufSupplyKosten [header] [⟨1, []⟩]
          (functionRows ++ []) (rufOracle inner.getD []) :=
        RufSupplyKosten.of_keinRuf rfl headerClean
      have bodyS := funktionRestProfil_rufSupplyKosten inner (pc + 1) decreases body hfun
      have codeEq : (decl (Decl.function fn ordinary params result valid decreases body
          distinct returns effects)).code = [header] ++
            ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid]) := by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          header, functionCode, List.append_assoc]
      rw [codeEq]
      simpa only [List.cons_append, List.nil_append, Option.getD_some] using
        (RufSupplyKosten.append headerS bodyS)
  | _ => exact RufSupplyKosten.of_keinRuf (by
      simp only [declRestProfil] at profile
      cases profile
      rfl) (declNichtFunktion_keinRuf tree (by cases tree <;> simp))

theorem unitBodyRestProfil_rufSupplyKosten (inner : Option KostenTabelle) (pc : Nat)
    (tree : UnitBody before after) {rows : KostenRestProfil}
    (profile : unitBodyRestProfil inner pc 0 tree = some rows) :
    RufSupplyKosten (unitBody tree).code rows [] (rufOracle inner.getD []) := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      exact RufSupplyKosten.nil [] (rufOracle inner.getD [])
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have leftS := declRestProfil_rufSupplyKosten inner pc first
        (by simpa only [KostenRestZeile.vor, List.map_nil] using hleft)
      have rightS := ih (pc + left.length) hright
      simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using
        (RufSupplyKosten.append leftS rightS)

end Gabbro.Core.Beobachtung
