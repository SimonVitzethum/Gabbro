module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufLiftOrt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem RufSupplyOrt.nil (suffix : List (Option KostenRestOrt)) : RufSupplyOrt [] [] suffix := by
  refine ⟨rfl, ?_⟩
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

private theorem codeLetzteRufFrei (front : List Befehl) (last : Befehl)
    (no : kostenTaktart last ≠ .ruf) :
    ∀ i b, (front ++ [last])[i]? = some b → kostenTaktart b = .ruf →
      i + 1 < (front ++ [last]).length := by
  intro i b lookup art
  by_cases before : i < front.length
  · have lookupFront : front[i]? = some b := by
      rw [← List.getElem?_append_left before]
      exact lookup
    have within := (List.getElem?_eq_some_iff.mp lookupFront).1
    simp only [List.length_append, List.length_singleton]
    omega
  · have lookupLast : [last][i - front.length]? = some b := by
      simpa only [List.getElem?_append_right (Nat.le_of_not_gt before)] using lookup
    have within := (List.getElem?_eq_some_iff.mp lookup).1
    simp only [List.length_append, List.length_singleton] at within
    have iEq : i - front.length = 0 := by omega
    simp only [iEq, List.getElem?_cons_zero, Option.some.injEq] at lookupLast
    subst b
    exact (no art).elim

private theorem declNichtFunktion_ruf_hatNachfolger (d : Decl before after) :
    ∀ i b, (decl d).code[i]? = some b → kostenTaktart b = .ruf → i + 1 < (decl d).code.length := by
  cases d with
  | function name ordinary params result valid measure body distinct returns effects vertrag =>
      let header := functionInstruction before name params result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      have lastEq : (decl (Decl.function name ordinary params result valid measure body distinct returns effects vertrag)).code =
          ([header] ++ (measurePrologue measure).code ++ (bracedBlock body).code) ++ [Befehl.rueckVoid] := by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          header, functionCode, List.append_assoc]
      rw [lastEq]
      exact codeLetzteRufFrei _ Befehl.rueckVoid
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | constant name ordinary written valid value staticValue fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact codeLetzteRufFrei (expr 0 value).code (.bindeWert 0 written.type true)
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | record exported name members valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      exact codeLetzteRufFrei [] (.definiereRecord name.val (recordLabels members) (recordTypes members))
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | tagged exported name first tail valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      exact codeLetzteRufFrei [] (.definiereVariante name.val (variantLabels (first :: tail))
        (variantPayloads (first :: tail)))
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | table item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      exact codeLetzteRufFrei [] (tableInstruction item)
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | effectGroup item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      exact codeLetzteRufFrei [] (.definiereEffektgruppe item.resolved)
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | environment name abi row secret =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      exact codeLetzteRufFrei [] (.waehleUmgebung name abi row)
        (by intro art; simp only [kostenTaktart] at art; cases art)
  | asyncFunction a =>
      let params := a.1.parameters.map fun p => (Parameter.written p).type
      let header := asyncFunctionHeader a.1.name params (writtenResult a.1.result)
        before.length (declaredEffects a.1.effects)
        (asyncPollBody a.1.name params (functionCode a.1.result none a.1.body))
      let front := [header, Befehl.lesen 0 0, Befehl.blockEnde 1] ++
        asyncPollPrologue a.1.name params 0 ++ (bracedBlock a.1.body).code
      have lastEq : (decl (Decl.asyncFunction a)).code = front ++ [Befehl.rueckVoid] := by
        simp only [decl, Fragment.mitScope_code, asyncFunctionFragment, asyncPollBody,
          functionCode, measurePrologue, Fragment.leer, Fragment.anhaengen, Fragment.einzel,
          List.nil_append, List.append_assoc, List.cons_append, front, params, header,
          asyncFunctionHeader, Fragment.functionHeader]
      rw [lastEq]
      exact codeLetzteRufFrei front Befehl.rueckVoid
        (by intro art; simp only [kostenTaktart] at art; cases art)

theorem declRestProfil_rufSupplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after)
    {rows : List (Option KostenRestOrt)}
    (profile : declRestProfil inner pc continuation tree = some rows)
    (suffix : List (Option KostenRestOrt)) :
    RufSupplyOrt (decl tree).code rows suffix := by
  cases htree : tree
  case function fn ordinary params result valid decreases body distinct returns effects vertrag =>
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
      have headerS : RufSupplyOrt [header] [some (⟨none, continuation.zahle 1⟩ : KostenRestOrt)]
          (functionRows.map (fun row => Option.map (KostenRestOrt.mk (some fn)) row) ++ suffix) :=
        RufSupplyOrt.of_keinRuf rfl headerClean
      have bodyS : RufSupplyOrt
          ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid])
          (functionRows.map (fun row => Option.map (KostenRestOrt.mk (some fn)) row)) suffix :=
        funktionRestProfil_rufSupplyOrt inner (pc + 1) decreases body fn hfun suffix
      have codeEq : (decl (Decl.function fn ordinary params result valid decreases body
          distinct returns effects vertrag)).code = [header] ++
            ((measurePrologue decreases).code ++ (bracedBlock body).code ++ [.rueckVoid]) := by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          header, functionCode, List.append_assoc]
      rw [codeEq]
      simpa only [htree, List.cons_append, List.nil_append] using (RufSupplyOrt.append headerS bodyS)
  all_goals
      simp only [htree, declRestProfil] at profile
      cases profile
      refine rufSupplyOrt_vor none continuation _ suffix ?_
      apply declNichtFunktion_ruf_hatNachfolger

theorem unitBodyRestProfil_rufSupplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (dispatch : Nat) (tree : UnitBody before after) {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows)
    (suffix : List (Option KostenRestOrt)) :
    RufSupplyOrt (unitBody tree).code rows suffix := by
  induction tree generalizing pc rows with
  | done =>
      cases profile
      exact RufSupplyOrt.nil suffix
  | @step before middle after first rest ih =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have leftS := declRestProfil_rufSupplyOrt inner pc continuation first hleft (right ++ suffix)
      have rightS := ih (pc + left.length) (rows := right) hright
      simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using
        (RufSupplyOrt.append leftS rightS)

theorem unitRestProfil_rufSupplyOrt {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    RufSupplyOrt (programm u).code rows [] := by
  obtain ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung profile
  subst rows
  let loaderPlaces : List (Option KostenRestOrt) :=
    [some (⟨none, (⟨1 + main + 1, []⟩ : KostenRestZeile)⟩ : KostenRestOrt),
      some (⟨none, (⟨1, []⟩ : KostenRestZeile)⟩ : KostenRestOrt)]
  have declS : RufSupplyOrt (unitBody u.2).code declRows loaderPlaces :=
    unitBodyRestProfil_rufSupplyOrt inner 0 (1 + main + 1) u.2 hdecls loaderPlaces
  have loaderS : RufSupplyOrt [.starte mainName, .ende] loaderPlaces [] := by
    refine ⟨rfl, ?_⟩
    intro i b lookup art owner row here
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
        subst b
        simp only [loaderPlaces, List.getElem?_cons_zero, Option.some.injEq] at here
        have hname : owner = none := congrArg KostenRestOrt.name here.symm
        have hrow : row = (⟨1 + main + 1, []⟩ : KostenRestZeile) := congrArg KostenRestOrt.zeile here.symm
        subst owner
        subst row
        refine ⟨(⟨1, []⟩ : KostenRestZeile), main, ?_, ?_⟩
        · simp only [loaderPlaces, List.cons_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · simp only [KostenRestZeile.zahle, KostenRestZeile.mk.injEq]
          refine ⟨?_, ?_⟩
          · omega
          · trivial
    | succ i =>
        cases i with
        | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at lookup
            subst b
            simp only [kostenTaktart] at art
            cases art
        | succ i =>
            simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup
  have total := RufSupplyOrt.append declS loaderS
  simpa only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    loaderPlaces, List.append_assoc, List.cons_append, List.nil_append] using total

end Gabbro.Core.Beobachtung
