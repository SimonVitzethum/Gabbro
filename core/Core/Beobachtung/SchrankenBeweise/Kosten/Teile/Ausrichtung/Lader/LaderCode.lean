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
      | exact expr_keinRuecken _ _
      | exact itemCode_keinRuecken _ _
      | exact labeledCode_keinRuecken _ _
      | exact caseCode_keinRuecken _ _
      | exact KeinRueckenbefehl.nil
termination_by structural tree

  theorem itemCode_keinRuecken (slot : Nat) (items : ExprItems scope types) :
      KeinRueckenbefehl (itemCode slot items).code := by
    cases items with
    | empty => simpa only [itemCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | next head tail =>
        simpa only [itemCode, Fragment.anhaengen] using
          KeinRueckenbefehl.append (expr_keinRuecken slot head) (itemCode_keinRuecken (slot + 1) tail)
termination_by structural items

  theorem labeledCode_keinRuecken (slot : Nat) (items : LabeledItems scope labels types) :
      KeinRueckenbefehl (labeledCode slot items).code := by
    cases items with
    | empty => simpa only [labeledCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | next _ head tail =>
        simpa only [labeledCode, Fragment.anhaengen] using
          KeinRueckenbefehl.append (expr_keinRuecken slot head) (labeledCode_keinRuecken (slot + 1) tail)
termination_by structural items

  theorem caseCode_keinRuecken (slot : Nat) (payload : CasePayload scope payload) :
      KeinRueckenbefehl (caseCode slot payload).code := by
    cases payload with
    | nullary _ => simpa only [caseCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | value expression => simpa only [caseCode] using expr_keinRuecken slot expression
termination_by structural payload

end

theorem optionCode_keinRuecken (slot : Nat) (value : OptionInitializer scope count) :
    KeinRueckenbefehl (optionCode slot value).code := by
  simp only [optionCode, Fragment.anhaengen, Fragment.einzel]
  apply KeinRueckenbefehl.append
  · cases value with
    | absent => simpa only [optionOperand, Fragment.leer] using (KeinRueckenbefehl.nil)
    | present value _ => simpa only [optionOperand] using expr_keinRuecken slot value
  · exact KeinRueckenbefehl.single (fun d h => by
      simp only [optionInstruction, Rueckkantenbefehl, reduceCtorEq, false_or, exists_false] at h)

/-- The part of a declaration the loader executes: its whole band except that
    a function declaration contributes only the header that skips the body. -/
def LaderDeclCode (tree : Decl before after) : List Befehl :=
  match tree with
  | Decl.function name ordinary parameters result valid measure body distinct returns effects =>
      (decl (Decl.function name ordinary parameters result valid measure body distinct returns effects)).code.take 1
  | Decl.asyncFunction args => (decl (Decl.asyncFunction args)).code.take 1
  | _ => (decl tree).code

theorem LaderDeclCode_keinRuecken (tree : Decl before after) :
    KeinRueckenbefehl (LaderDeclCode tree) := by
  cases tree with
  | constant name ordinary written valid value static fits =>
      simpa only [LaderDeclCode, decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code] using
        KeinRueckenbefehl.append (expr_keinRuecken 0 value)
          (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h))
  | record exported name fields valid distinct =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.definiereRecord name.val (recordLabels fields) (recordTypes fields)])
  | tagged exported name first tail valid distinct =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.definiereVariante name.val (variantLabels (first :: tail))
            (variantPayloads (first :: tail))])
  | table item =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [tableInstruction item])
  | effectGroup item =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.definiereEffektgruppe item.resolved])
  | environment name abi row secret =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (KeinRueckenbefehl.single (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h) :
          KeinRueckenbefehl [Befehl.waehleUmgebung name abi row])
  | asyncFunction args =>
      simp only [LaderDeclCode]
      -- The header is the first instruction and is a `definiere`.
      rw [show (decl (Decl.asyncFunction args : Decl before before)).code.take 1 =
        [asyncFunctionHeader args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
          (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
          (asyncPollBody args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
            (functionCode args.1.result none args.1.body))] by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          asyncFunctionFragment, List.take_cons]]
      exact KeinRueckenbefehl.single (fun d h => by
        simp only [asyncFunctionHeader, Fragment.functionHeader, Rueckkantenbefehl,
          reduceCtorEq, false_or, exists_false] at h)
  | function name ordinary parameters result valid measure body distinct returns effects =>
      simp only [LaderDeclCode]
      rw [show (decl (Decl.function name ordinary parameters result valid measure body
          distinct returns effects : Decl before before)).code.take 1 =
        [functionInstruction before name parameters result measure.isSome
          (functionCode result measure body) (declaredEffects effects)] by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          List.take_cons]]
      exact KeinRueckenbefehl.single (fun d h => by
        simp only [functionInstruction, Fragment.functionHeader, Rueckkantenbefehl,
          reduceCtorEq, false_or, exists_false] at h)

end Gabbro.Core.Beobachtung
