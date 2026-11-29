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

private theorem keinRuecken_einzel (b : Befehl) (h : ∀ d, ¬ Rueckkantenbefehl d b) :
    KeinRueckenbefehl [b] := KeinRueckenbefehl.single h

private theorem keinRuecken_konstrukt (b : Befehl)
    (h : ∀ d, b = .zurueckSprung d ∨ (∃ index, b = .forNaechster d index) → False) :
    KeinRueckenbefehl [b] :=
  KeinRueckenbefehl.single (fun d edge => h d (by simpa only [Rueckkantenbefehl] using edge))

mutual

  theorem expr_keinRuecken (slot : Nat) {scope : Scope} {type : Ty .value} (tree : Expr scope type) :
      KeinRueckenbefehl (expr slot tree).code :=
    match tree with
    | .lit value => by
        simp only [expr, Fragment.einzel]
        exact keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)
    | .binary op left right => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot left) (expr_keinRuecken (slot + 1) right))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .trueLit => by
        simp only [expr, Fragment.einzel]
        exact keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)
    | .falseLit => by
        simp only [expr, Fragment.einzel]
        exact keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)
    | .variable ref _ _ => by
        simp only [expr, Fragment.einzel]
        exact keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)
    | .negativeLit value => by
        simp only [expr, Fragment.einzel]
        exact keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)
    | .neg operand => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (expr_keinRuecken slot operand)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .not operand => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (expr_keinRuecken slot operand)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .div left right _ => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot left) (expr_keinRuecken (slot + 1) right))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .compare op left right => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot left) (expr_keinRuecken (slot + 1) right))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .logic op left right => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot left)
            (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)))
          (expr_keinRuecken slot right)
    | .arrayValue (types := types) (element := element) items _ _ => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (itemCode_keinRuecken slot items)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .arrayIndex base index _ _ => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot base) (expr_keinRuecken (slot + 1) index))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .tupleValue first second rest => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append
            (KeinRueckenbefehl.append (expr_keinRuecken slot first) (expr_keinRuecken (slot + 1) second))
            (itemCode_keinRuecken (slot + 2) rest))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .tupleField base index => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (expr_keinRuecken slot base)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .recordValue ref args fields _ => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (labeledCode_keinRuecken slot args)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .recordField base _ index _ _ => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (expr_keinRuecken slot base)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .variantValue payload => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (caseCode_keinRuecken slot payload)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .textLiteral decoded => by
        simp only [expr, Fragment.einzel]
        exact keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h)
    | .textConcat left right => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot left) (expr_keinRuecken (slot + 1) right))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .textIndex base offset => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append (expr_keinRuecken slot base) (expr_keinRuecken (slot + 1) offset))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .substring base first last => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (KeinRueckenbefehl.append
            (KeinRueckenbefehl.append (expr_keinRuecken slot base) (expr_keinRuecken (slot + 1) first))
            (expr_keinRuecken (slot + 2) last))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .textLength base => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append (expr_keinRuecken slot base)
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
    | .optionIsSome ref _ _ => by
        simp only [expr, Fragment.anhaengen, Fragment.einzel]
        exact KeinRueckenbefehl.append
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
termination_by structural tree

  theorem itemCode_keinRuecken (slot : Nat) {scope : Scope} {types : List (Ty .value)}
      (items : ExprItems scope types) : KeinRueckenbefehl (itemCode slot items).code :=
    match items with
    | .empty => by simpa only [itemCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | .next head tail => by
        simpa only [itemCode, Fragment.anhaengen] using
          KeinRueckenbefehl.append (expr_keinRuecken slot head) (itemCode_keinRuecken (slot + 1) tail)
termination_by structural items

  theorem labeledCode_keinRuecken (slot : Nat) {scope : Scope} {labels : List Identifier}
      {types : List (Ty .value)} (items : LabeledItems scope labels types) :
      KeinRueckenbefehl (labeledCode slot items).code :=
    match items with
    | .empty => by simpa only [labeledCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | .next _ head tail => by
        simpa only [labeledCode, Fragment.anhaengen] using
          KeinRueckenbefehl.append (expr_keinRuecken slot head) (labeledCode_keinRuecken (slot + 1) tail)
termination_by structural items

  theorem caseCode_keinRuecken (slot : Nat) {scope : Scope} {type : Option (Ty .value)}
      (payload : CasePayload scope type) : KeinRueckenbefehl (caseCode slot payload).code :=
    match payload with
    | .nullary _ => by simpa only [caseCode, Fragment.leer] using (KeinRueckenbefehl.nil)
    | .value expression => by simpa only [caseCode] using expr_keinRuecken slot expression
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
          (keinRuecken_konstrukt _ (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
  | record exported name fields valid distinct =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (keinRuecken_konstrukt (Befehl.definiereRecord name.val (recordLabels fields) (recordTypes fields))
          (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
  | tagged exported name first tail valid distinct =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (keinRuecken_konstrukt (Befehl.definiereVariante name.val (variantLabels (first :: tail))
          (variantPayloads (first :: tail))) (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
  | table item =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (keinRuecken_konstrukt (tableInstruction item) (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
  | effectGroup item =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (keinRuecken_konstrukt (Befehl.definiereEffektgruppe item.resolved)
          (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
  | environment name abi row secret =>
      simpa only [LaderDeclCode, decl, Fragment.einzel, Fragment.mitScope_code] using
        (keinRuecken_konstrukt (Befehl.waehleUmgebung name abi row)
          (by intro d h; rcases h with h | ⟨_, h⟩ <;> cases h))
  | asyncFunction args =>
      simp only [LaderDeclCode]
      rw [show (decl (Decl.asyncFunction args : Decl before before)).code.take 1 =
        [asyncFunctionHeader args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
          (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
          (asyncPollBody args.1.name (args.1.parameters.map fun p => (Parameter.written p).type)
            (functionCode args.1.result none args.1.body))] by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          asyncFunctionFragment, List.take_cons, List.cons_append, List.nil_append]]
      exact keinRuecken_konstrukt _ (by
        intro d h
        simp only [asyncFunctionHeader, Fragment.functionHeader, Rueckkantenbefehl,
          reduceCtorEq, false_or, exists_false] at h)
  | function name ordinary parameters result valid measure body distinct returns effects =>
      simp only [LaderDeclCode]
      rw [show (decl (Decl.function name ordinary parameters result valid measure body
          distinct returns effects : Decl before before)).code.take 1 =
        [functionInstruction before name parameters result measure.isSome
          (functionCode result measure body) (declaredEffects effects)] by
        simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
          List.take_cons, List.cons_append, List.nil_append]]
      exact keinRuecken_konstrukt _ (by
        intro d h
        simp only [functionInstruction, Fragment.functionHeader, Rueckkantenbefehl,
          reduceCtorEq, false_or, exists_false] at h)

end Gabbro.Core.Beobachtung
