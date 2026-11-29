/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/LaderZaehlungStatik.lean
  Subject:   A definition header jumps over a function body that emits no global
             extension, so the extension count of the taken loader prefix is
             unchanged by the jump.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.LaderZaehlungBasis
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem zaehleVerlaengert_nach_definiere_mitPrefix :
    ∀ {before after : Scope} (body : UnitBody before after) (vor : UnitBody [] before)
      {pc : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
      {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)},
      ((unitBody vor).code ++ (unitBody body).code ++
        [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) →
      (∃ sp ∈ LaderSpans body (unitBody vor).code.length, sp.1 ≤ pc ∧ pc < sp.2) →
      zaehleVerlaengert (((unitBody vor).code ++ (unitBody body).code ++
        [Befehl.starte mainName, Befehl.ende]).take (pc + skip)) =
      zaehleVerlaengert (((unitBody vor).code ++ (unitBody body).code ++
        [Befehl.starte mainName, Befehl.ende]).take pc) := by
  intro before after body
  induction body with
  | done =>
      intro vor pc name ps res g skip m calls eff lookup here
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [unitBody, Fragment.leer, List.nil_append, List.append_nil] at lookup
      simp only [LaderSpans, List.mem_cons, List.not_mem_nil, or_false] at spMem
      rcases spMem with rfl | rfl
      · have pcEq : pc = (unitBody vor).code.length := by omega
        subst pc
        have lk : [Befehl.starte mainName, Befehl.ende][0]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] using lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        cases lk
      · have pcEq : pc = (unitBody vor).code.length + 1 := by omega
        subst pc
        have hle : (unitBody vor).code.length ≤ (unitBody vor).code.length + 1 := Nat.le_succ _
        rw [List.getElem?_append_right hle] at lookup
        have idx : (unitBody vor).code.length + 1 - (unitBody vor).code.length = 1 := by omega
        rw [idx] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at lookup
        cases lookup
  | @step before middle after first rest ih =>
      intro vor pc name ps res g skip m calls eff lookup here
      simp only [unitBody, Fragment.anhaengen] at lookup ⊢
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have hleBand : (LaderDeclCode first).length ≤ (decl first).code.length :=
          LaderDeclCode.laenge_le first
        have iEq : pc - (unitBody vor).code.length < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - (unitBody vor).code.length]? =
            some (Befehl.definiere name ps res g skip m calls eff) := by
          have lookup1 : (((unitBody vor).code ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using lookup
          have hle2 : pc < (unitBody vor).code.length + (decl first).code.length := by omega
          rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at lookup1
          rw [List.getElem?_append_right lo] at lookup1
          simpa only [Nat.add_sub_cancel_left] using lookup1
        obtain ⟨i0, hskip⟩ := LaderDeclCode.definiere_skip first (m := 0) iEq declLookup
        have pcEq : pc = (unitBody vor).code.length := by omega
        subst pc
        have hdekl : globaleDeklZahl first = 0 := by
          cases first with
          | function fn ordinary parameters result valid measure body distinct returns effects => rfl
          | asyncFunction args => rfl
          | constant cn ordinary written valid value static fits =>
              exfalso
              have dl : ((expr 0 value).code ++
                  [Befehl.bindeWert 0 written.type true])[0]? =
                  some (Befehl.definiere name ps res g skip m calls eff) := by
                simpa only [i0, decl, Fragment.anhaengen, Fragment.einzel,
                  Fragment.mitScope_code] using declLookup
              by_cases within : 0 < (expr 0 value).code.length
              · rw [List.getElem?_append_left within] at dl
                exact ((Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) 0
                  (Befehl.definiere name ps res g skip m calls eff) dl
                  name ps res g skip m calls eff) rfl)
              · have hnil : (expr 0 value).code.length = 0 := by omega
                rw [List.getElem?_append_right (Nat.le_of_not_gt within)] at dl
                simp only [List.getElem?_cons_zero, Option.some.injEq] at dl
                cases dl
          | record exported cn fields valid distinct =>
              exfalso
              have dl := declLookup
              simp only [i0, decl, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_cons_zero, Option.some.injEq] at dl
              cases dl
          | tagged exported cn hd tl valid distinct =>
              exfalso
              have dl := declLookup
              simp only [i0, decl, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_cons_zero, Option.some.injEq] at dl
              cases dl
          | table item =>
              exfalso
              have dl := declLookup
              simp only [i0, decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
                List.getElem?_cons_zero, Option.some.injEq] at dl
              cases dl
          | effectGroup item =>
              exfalso
              have dl := declLookup
              simp only [i0, decl, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_cons_zero, Option.some.injEq] at dl
              cases dl
          | environment cn abi row secret =>
              exfalso
              have dl := declLookup
              simp only [i0, decl, Fragment.einzel, Fragment.mitScope_code,
                List.getElem?_cons_zero, Option.some.injEq] at dl
              cases dl
        rw [hskip]
        simp only [List.append_assoc] at lookup ⊢
        rw [show ((unitBody vor).code ++
            ((decl first).code ++ ((unitBody rest).code ++
              [Befehl.starte mainName, Befehl.ende]))).take
              ((unitBody vor).code.length + (decl first).code.length) =
            (unitBody vor).code ++ (decl first).code by
              rw [List.take_left]
              have hsub : (unitBody vor).code.length + (decl first).code.length -
                  (unitBody vor).code.length = (decl first).code.length := by omega
              rw [hsub, List.take_left]]
        rw [show ((unitBody vor).code ++
            ((decl first).code ++ ((unitBody rest).code ++
              [Befehl.starte mainName, Befehl.ende]))).take (unitBody vor).code.length =
            (unitBody vor).code by
              rw [List.take_left]]
        rw [zaehleVerlaengert_append, decl_zaehleVerlaengert, hdekl, Nat.add_zero]
      · have ihHere : ∃ sp ∈ LaderSpans rest
            ((unitBody vor).code.length + (decl first).code.length), sp.1 ≤ pc ∧ pc < sp.2 :=
          ⟨sp, spRest, lo, hi⟩
        let one : UnitBody before middle := .step first .done
        let vor' : UnitBody [] middle := unitBodyAnhaengen vor one
        have prefCode : (unitBody vor').code =
            (unitBody vor).code ++ (decl first).code := by
          dsimp only [vor', one]
          rw [unitBody_anhaengen_code]
          simp only [unitBody, Fragment.anhaengen, Fragment.leer, List.nil_append, List.append_nil]
        have lookup' : ((unitBody vor').code ++ (unitBody rest).code ++
            [Befehl.starte mainName, Befehl.ende])[pc]? =
              some (Befehl.definiere name ps res g skip m calls eff) := by
          rw [prefCode]
          simpa only [List.append_assoc] using lookup
        have ihHere' : ∃ sp ∈ LaderSpans rest (unitBody vor').code.length,
            sp.1 ≤ pc ∧ pc < sp.2 := by
          simpa only [prefCode, List.length_append] using ihHere
        have result := ih vor' lookup' ihHere'
        rw [prefCode] at result
        simpa only [List.append_assoc] using result

theorem zaehleVerlaengert_nach_definiere (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (here : LaderPcUnit u pc)
    (lookup : (programm u).code[pc]? = some (Befehl.definiere name ps res g skip m calls eff)) :
    zaehleVerlaengert ((programm u).code.take (pc + skip)) =
      zaehleVerlaengert ((programm u).code.take pc) := by
  have codeEq : (programm u).code = (unitBody u.2).code ++
      [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup ⊢
  have hnil : (unitBody (UnitBody.done : UnitBody [] [])).code = [] := rfl
  rw [← hnil] at lookup
  have here' : ∃ sp ∈ LaderSpans u.2 0, sp.1 ≤ pc ∧ pc < sp.2 := by
    simpa only [LaderPcUnit] using here
  simpa only [hnil, List.nil_append] using
    (zaehleVerlaengert_nach_definiere_mitPrefix u.2 (UnitBody.done : UnitBody [] [])
      (pc := pc) (name := name) (ps := ps) (res := res) (g := g) (skip := skip)
      (m := m) (calls := calls) (eff := eff)
      (by simpa only [hnil, List.nil_append] using lookup)
      (by simpa only [hnil, List.length_nil] using here'))

end Gabbro.Core.Ast.InternalState
