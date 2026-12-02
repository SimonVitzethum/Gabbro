/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/LaderKopfZaehlung.lean
  Subject:   At a loader position holding a definition header, the header's
             globals operand is exactly the number of global-extending commands
             in the executed vor of the elaborated program. Together with the
             run-level loader counting invariant this discharges the install
             premise of the function-bound invariant.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageBruecke
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinGemessenKopf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- The globals operand of a definition header emitted by a declaration equals
    the height of the scope before that declaration, and the header is the first
    instruction of the declaration. -/
private theorem definiere_decl_gleich {before after : Scope} (d : Decl before after)
    {i : Nat} {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat}
    {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (inside : i < (LaderDeclCode d).length)
    (lookup : (decl d).code[i]? = some (.definiere name ps res g skip m calls eff)) :
    g = before.length ∧ i = 0 := by
  obtain ⟨i0, hskip⟩ := LaderDeclCode.definiere_skip d (m := 0) inside lookup
  subst i
  cases d with
  | function fn ordinary parameters result valid measure body distinct returns effects vertrag =>
      let head := functionInstruction before fn parameters result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      have headLookup : (decl (Decl.function fn ordinary parameters result valid measure body
          distinct returns effects vertrag : Decl before before)).code[0]? = some head := by
        simp only [head, decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.cons_append, List.getElem?_cons_zero]
      have bEq : head = .definiere name ps res g skip m calls eff :=
        Option.some.inj (headLookup.symm.trans lookup)
      have hg : Befehl.globaleZahl head = some before.length := by
        dsimp only [head, functionInstruction, Fragment.functionHeader, Befehl.globaleZahl]
      rw [bEq] at hg
      simp only [Befehl.globaleZahl, Option.some.injEq] at hg
      exact ⟨hg, rfl⟩
  | asyncFunction args =>
      let head := asyncFunctionHeader args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
        (asyncPollBody args.1.name
          (args.1.parameters.map fun p => (Parameter.written p).type)
          (functionCode args.1.result none args.1.body))
      have headLookup : (decl (Decl.asyncFunction args : Decl before before)).code[0]? = some head := by
        simp only [head, decl, Fragment.mitScope_code, asyncFunctionFragment,
          Fragment.anhaengen, Fragment.einzel, List.cons_append, List.getElem?_cons_zero]
      have bEq : head = .definiere name ps res g skip m calls eff :=
        Option.some.inj (headLookup.symm.trans lookup)
      have hg : Befehl.globaleZahl head = some before.length := by
        dsimp only [head, asyncFunctionHeader, Fragment.functionHeader, Befehl.globaleZahl]
      rw [bEq] at hg
      simp only [Befehl.globaleZahl, Option.some.injEq] at hg
      exact ⟨hg, rfl⟩
  | constant cn ordinary written valid value static fits =>
      exfalso
      have exprLookup : (expr 0 value).code[0]? = some (.definiere name ps res g skip m calls eff) := by
        have within : 0 < (expr 0 value).code.length := by
          cases value <;> simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
            List.length_append, List.length_cons, List.length_nil] <;> omega
        simpa only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          List.getElem?_append_left within] using lookup
      exact Ausdruckscode.keinDefiniere (expr_ausdruckscode 0 value) 0
        (.definiere name ps res g skip m calls eff) exprLookup name ps res g skip m calls eff rfl
  | record exported cn fields valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup
  | tagged exported cn first tail valid distinct =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup
  | table item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, tableInstruction,
        List.getElem?_cons_zero, Option.some.injEq] at lookup
      cases lookup
  | effectGroup item =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup
  | environment cn abi row secret =>
      exfalso
      simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.getElem?_cons_zero,
        Option.some.injEq] at lookup
      cases lookup

/-- Counting lemma with an explicit elaborated prefix. The globals operand of a
    header in a loader band equals the extension count of all commands preceding
    it. -/
private theorem laderkopf_zaehle_mitPrefix :
    ∀ {before after : Scope} (body : UnitBody before after)
      (vor : UnitBody [] before) {pc : Nat} {name : Identifier}
      {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
      {calls : List Rufstelle} {eff : Option (List CarrierEffect)},
      ((unitBody vor).code ++ (unitBody body).code ++
        [Befehl.starte mainName, Befehl.ende])[pc]? =
          some (.definiere name ps res g skip m calls eff) →
      (∃ sp ∈ LaderSpans body (unitBody vor).code.length,
        sp.1 ≤ pc ∧ pc < sp.2) →
      g = zaehleVerlaengert (((unitBody vor).code ++ (unitBody body).code ++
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
            some (.definiere name ps res g skip m calls eff) := by
          simpa only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] using lookup
        simp only [List.getElem?_cons_zero, Option.some.injEq] at lk
        cases lk
      · have pcEq : pc = (unitBody vor).code.length + 1 := by omega
        subst pc
        have hle : (unitBody vor).code.length ≤ (unitBody vor).code.length + 1 := Nat.le_succ _
        rw [List.getElem?_append_right hle] at lookup
        have idx : (unitBody vor).code.length + 1 - (unitBody vor).code.length = 1 := by omega
        rw [idx] at lookup
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at lookup
        cases lookup
  | @step before middle after first rest ih =>
      intro vor pc name ps res g skip m calls eff lookup here
      simp only [unitBody, Fragment.anhaengen] at lookup
      rcases here with ⟨sp, spMem, lo, hi⟩
      simp only [LaderSpans, List.mem_append, List.mem_singleton] at spMem
      rcases spMem with spFirst | spRest
      · subst sp
        have prefLen : (unitBody vor).code.length = (unitBody vor).code.length := rfl
        have iEq : pc - (unitBody vor).code.length < (LaderDeclCode first).length := by omega
        have declLookup : (decl first).code[pc - (unitBody vor).code.length]? =
            some (.definiere name ps res g skip m calls eff) := by
          have lookup1 : (((unitBody vor).code ++ (decl first).code) ++
              ((unitBody rest).code ++ [Befehl.starte mainName, Befehl.ende]))[pc]? =
              some (.definiere name ps res g skip m calls eff) := by
            simpa only [List.append_assoc] using lookup
          have hle2 : pc < (unitBody vor).code.length + (decl first).code.length := by
            have le := LaderDeclCode.laenge_le first
            omega
          rw [List.getElem?_append_left (by simpa only [List.length_append] using hle2)] at lookup1
          have hle : (unitBody vor).code.length ≤ pc := by omega
          rw [List.getElem?_append_right hle] at lookup1
          simpa only [Nat.add_sub_cancel_left] using lookup1
        obtain ⟨hg, hi0⟩ := definiere_decl_gleich first iEq declLookup
        have pcEq : pc = (unitBody vor).code.length := by omega
        subst pc
        have hscore : zaehleVerlaengert (unitBody vor).code = zaehleGlobaleDekl vor :=
          unitBody_zaehleVerlaengert vor
        have hl := zaehleGlobaleDekl_eq vor
        simp only [List.length_nil, Nat.zero_add] at hl
        have hgScope : g = zaehleVerlaengert (unitBody vor).code := by omega
        have takeEq : ((unitBody vor).code ++
            ((decl first).code ++ (unitBody rest).code) ++
            [Befehl.starte mainName, Befehl.ende]).take (unitBody vor).code.length =
            (unitBody vor).code := by
          simp only [List.append_assoc, List.take_left]
        change g = zaehleVerlaengert (((unitBody vor).code ++
          ((decl first).code ++ (unitBody rest).code) ++
          [Befehl.starte mainName, Befehl.ende]).take (unitBody vor).code.length)
        rw [takeEq]
        exact hgScope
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
              some (.definiere name ps res g skip m calls eff) := by
          rw [prefCode]
          simpa only [List.append_assoc] using lookup
        have ihHere' : ∃ sp ∈ LaderSpans rest (unitBody vor').code.length,
            sp.1 ≤ pc ∧ pc < sp.2 := by
          simpa only [prefCode, List.length_append] using ihHere
        have result := ih vor' lookup' ihHere'
        rw [prefCode] at result
        simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using result
termination_by body

/-- The header's globals operand is the extension count of the executed prefix
    of the whole elaborated unit. -/
theorem definiere_globale_zaehle_unit (u : Ast.Unit) {pc : Nat} {name : Identifier}
    {ps : List (Ty .value)} {res : Option (Ty .value)} {g skip : Nat} {m : Bool}
    {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (here : LaderPcUnit u pc)
    (lookup : (programm u).code[pc]? = some (.definiere name ps res g skip m calls eff)) :
    g = zaehleVerlaengert ((programm u).code.take pc) := by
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
    (laderkopf_zaehle_mitPrefix u.2 (UnitBody.done : UnitBody [] [])
      (pc := pc) (name := name) (ps := ps) (res := res) (g := g) (skip := skip)
      (m := m) (calls := calls) (eff := eff)
      (by simpa only [hnil, List.nil_append] using lookup)
      (by simpa only [hnil, List.length_nil] using here'))

end Gabbro.Core.Ast.InternalState
