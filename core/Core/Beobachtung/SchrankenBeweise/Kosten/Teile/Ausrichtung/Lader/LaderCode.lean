module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A code band that contains no back-edge instruction at any position. -/
def KeinRueckenbefehl (code : List Befehl) : Prop :=
  ∀ (i : Nat) (b : Befehl) (d : Nat), code[i]? = some b → ¬ Rueckkantenbefehl d b

theorem KeinRueckenbefehl.nil : KeinRueckenbefehl [] := by
  intro i b d lookup
  simp only [List.getElem?_nil] at lookup
  cases lookup

theorem KeinRueckenbefehl.append {code tail : List Befehl}
    (front : KeinRueckenbefehl code) (back : KeinRueckenbefehl tail) :
    KeinRueckenbefehl (code ++ tail) := by
  intro i b d lookup edge
  by_cases inside : i < code.length
  · exact front i b d ((List.getElem?_append_left inside).symm.trans lookup) edge
  · exact back (i - code.length) b d
      ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup) edge

theorem KeinRueckenbefehl.single {b : Befehl} (no : ∀ d, ¬ Rueckkantenbefehl d b) :
    KeinRueckenbefehl [b] := by
  intro i instr d lookup edge
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst instr
      exact no d edge
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup

private theorem keinBackBefehl (b : Befehl) (h : b = .zurueckSprung _ ∨ ∃ index, b = .forNaechster _ index) : False := by
  rcases h with h | ⟨_, h⟩ <;> cases h

mutual

  theorem expr_keinRuecken (slot : Nat) (tree : Expr scope type) :
      KeinRueckenbefehl (expr slot tree).code := by
    cases tree <;>
      simp only [expr, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
        Fragment.mitScope_code, Fragment.mitGrenzen_code]
    all_goals repeat' first
      | apply KeinRueckenbefehl.append
      | exact KeinRueckenbefehl.single (fun d h => by
          rcases h with h | ⟨_, h⟩ <;> cases h)
      | exact itemCode_keinRuecken _ _
      | exact labeledCode_keinRuecken _ _
      | exact caseCode_keinRuecken _ _
      | exact KeinRueckenbefehl.nil

  theorem itemCode_keinRuecken (slot : Nat) (items : ExprItems scope types) :
      KeinRueckenbefehl (itemCode slot items).code := by
    cases items with
    | empty => simpa only [itemCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | next head tail =>
        simpa only [itemCode, Fragment.anhaengen] using
          KeinRueckenbefehl.append (expr_keinRuecken slot head) (itemCode_keinRuecken (slot + 1) tail)

  theorem labeledCode_keinRuecken (slot : Nat) (items : LabeledItems scope labels types) :
      KeinRueckenbefehl (labeledCode slot items).code := by
    cases items with
    | empty => simpa only [labeledCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | next _ head tail =>
        simpa only [labeledCode, Fragment.anhaengen] using
          KeinRueckenbefehl.append (expr_keinRuecken slot head) (labeledCode_keinRuecken (slot + 1) tail)

  theorem caseCode_keinRuecken (slot : Nat) (payload : CasePayload scope payload) :
      KeinRueckenbefehl (caseCode slot payload).code := by
    cases payload with
    | nullary _ => simpa only [caseCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | value expression => simpa only [caseCode] using expr_keinRuecken slot expression

end

theorem optionCode_keinRuecken (slot : Nat) (value : OptionInitializer scope count) :
    KeinRueckenbefehl (optionCode slot value).code := by
  cases value with
  | absent => simpa only [optionCode, Fragment.leer] using (KeinRueckenbefehl.nil)
  | present value _ => simpa only [optionCode] using expr_keinRuecken slot value

/-- A declaration that is not a function definition has a straight-line band. -/
theorem decl_keinRuecken (tree : Decl before after)
    (notFun : ∀ (name : Identifier) (ordinary : directName name) (parameters : List (Parameter before))
      (result : Option WrittenType) (valid : ∀ t ∈ result.toList, WrittenType.valid before t)
      (measure : Option (Measure (functionScope before parameters)))
      (body : BracedBlock (writtenResult result) (functionScope before parameters))
      (distinct : (parameters.map (fun p => p.name.val)).Nodup)
      (returns : result.isSome = true → body.returns = true)
      (effects : Option (EffectClause before parameters)),
      tree ≠ Decl.function name ordinary parameters result valid measure body distinct returns effects)
    (notAsync : ∀ (args : Surface.AsyncFunctionArgs before), tree ≠ Decl.asyncFunction args) :
    KeinRueckenbefehl (decl tree).code := by
  cases tree with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinRueckenbefehl.append (expr_keinRuecken 0 value)
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h))
  | record exported name fields valid distinct =>
      simpa only [decl, Fragment.mitScope_code, Fragment.einzel] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.definiereRecord name.val (recordLabels fields) (recordTypes fields)])
  | tagged exported name first tail valid distinct =>
      simpa only [decl, Fragment.mitScope_code, Fragment.einzel] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.definiereVariante name.val (variantLabels (first :: tail))
            (variantPayloads (first :: tail))])
  | table item =>
      simpa only [decl, Fragment.mitScope_code, Fragment.einzel] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [tableInstruction item])
  | effectGroup item =>
      simpa only [decl, Fragment.mitScope_code, Fragment.einzel] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.definiereEffektgruppe item.resolved])
  | environment name abi row secret =>
      simpa only [decl, Fragment.mitScope_code, Fragment.einzel] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.waehleUmgebung name abi row])
  | function name ordinary parameters result valid measure body distinct returns effects =>
      exact (notFun name ordinary parameters result valid measure body distinct returns effects rfl).elim
  | asyncFunction args => exact (notAsync args rfl).elim

/-- The header instruction of a function declaration is straight-line. -/
theorem kopf_keinRuecken (tree : Decl before after)
    (istFunktion : (∃ name ordinary parameters result valid measure body distinct returns effects,
      tree = Decl.function name ordinary parameters result valid measure body distinct returns effects) ∨
      ∃ args, tree = Decl.asyncFunction args) :
    KeinRueckenbefehl [(decl tree).code[0]?.getD Befehl.ende] := by
  rcases istFunktion with ⟨name, ordinary, parameters, result, valid, measure, body, distinct, returns, effects, rfl⟩ |
    ⟨args, rfl⟩
  · simp only [decl, Fragment.anhaengen, Fragment.einzel, List.getElem?_cons_zero]
    exact KeinRueckenbefehl.single (fun d h => by
      simp only [functionInstruction, Fragment.functionHeader, Rueckkantenbefehl,
        reduceCtorEq, false_or, exists_false] at h)
  · simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel, List.getElem?_cons_zero]
    exact KeinRueckenbefehl.single (fun d h => by
      simp only [asyncFunctionFragment, asyncFunctionHeader, Fragment.functionHeader,
        Rueckkantenbefehl, reduceCtorEq, false_or, exists_false] at h)

end Gabbro.Core.Beobachtung
