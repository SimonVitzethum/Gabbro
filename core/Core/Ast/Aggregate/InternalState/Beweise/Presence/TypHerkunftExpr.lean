/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypHerkunftExpr.lean
  Subject:   Static origin of numeric-fact commands inside a source expression's
             emitted code. Every command whose `requiresNumericFacts` holds in
             `(expr slot e).code` is located at a known offset of a sub-expression
             of `e`. No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Aggregate.InternalState.StaticCheck

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The guarded numeric commands whose operands and extra typed values come from
    a preceding expression evaluation. The other numeric-fact commands (`.lesen`,
    `.blockEnde`, `.zuweisen`, `.setzeRecordFeld`) decode without an expression
    value or are statement commands accounted for separately. -/
def IstAusdruckskopf (b : Befehl) : Bool :=
  match b with
  | .liesArray .. | .textIndex .. | .substring .. | .textLength .. => true
  | _ => false

theorem IstAusdruckskopf.requires (b : Befehl) (head : IstAusdruckskopf b = true) :
    requiresNumericFacts b = true := by
  cases b <;> simp only [IstAusdruckskopf, requiresNumericFacts, numericOperandDecoder,
    Option.isSome_some, Option.isSome_none, Bool.false_eq_true] at head ⊢

/-- Every expression-emitted numeric command in a code list comes from some source
    expression: the list splits as `before ++ (expr slot e).code ++ after` and the
    command sits at offset `k` of that expression's code, so its absolute position
    is `before.length + k`. -/
def NumerischHerkunft (code : List Befehl) : Prop :=
  ∀ (pc : Nat) (b : Befehl), code[pc]? = some b → IstAusdruckskopf b = true →
    ∃ (before after : List Befehl) (S : Scope) (τ : Ty .value) (e : Expr S τ)
      (slot k : Nat),
      code = before ++ (expr slot e).code ++ after ∧
      (expr slot e).code[k]? = some b ∧
      pc = before.length + k

private theorem herkunft_nil : NumerischHerkunft [] := by
  intro pc b hpc _
  simp only [List.getElem?_nil, reduceCtorEq] at hpc

private theorem herkunft_append {a b : List Befehl}
    (ha : NumerischHerkunft a) (hb : NumerischHerkunft b) : NumerischHerkunft (a ++ b) := by
  intro pc cmd hpc num
  by_cases inside : pc < a.length
  · have hpcA : a[pc]? = some cmd := (List.getElem?_append_left inside).symm.trans hpc
    obtain ⟨before, after, S, τ, e, slot, k, layout, atk, pos⟩ := ha pc cmd hpcA num
    refine ⟨before, after ++ b, S, τ, e, slot, k, ?_, atk, pos⟩
    rw [layout]
    simp only [List.append_assoc]
  · have hpcB : b[pc - a.length]? = some cmd := by
      rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at hpc
      exact hpc
    obtain ⟨before, after, S, τ, e, slot, k, layout, atk, pos⟩ :=
      hb (pc - a.length) cmd hpcB num
    refine ⟨a ++ before, after, S, τ, e, slot, k, ?_, atk, ?_⟩
    · rw [layout]
      simp only [List.append_assoc]
    · simp only [List.length_append]
      omega

private theorem herkunft_nonnum (b : Befehl)
    (h : IstAusdruckskopf b = false) : NumerischHerkunft [b] := by
  intro pc cmd hpc head
  cases pc with
  | zero =>
      have eq : b = cmd := Option.some.inj (by simpa using hpc)
      subst cmd
      rw [h] at head
      cases head
  | succ pc => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hpc

/-- Append a single numeric-fact command that is the last instruction of the
    whole expression `e`; the whole expression is then its own source witness. -/
private theorem herkunft_append_num {a : List Befehl} {cmd : Befehl}
    (ha : NumerischHerkunft a) (req : IstAusdruckskopf cmd = true)
    {S : Scope} {τ : Ty .value} (e : Expr S τ) (slot : Nat)
    (layout : (expr slot e).code = a ++ [cmd]) : NumerischHerkunft (a ++ [cmd]) := by
  intro pc c hpc num
  by_cases inside : pc < a.length
  · obtain ⟨before, after, S, τ, e, slot, k, layout', atk, pos⟩ :=
      ha pc c ((List.getElem?_append_left inside).symm.trans hpc) num
    refine ⟨before, after ++ [cmd], S, τ, e, slot, k, ?_, atk, pos⟩
    rw [layout']
    simp only [List.append_assoc]
  · have tail : [cmd][pc - a.length]? = some c := by
      rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at hpc
      exact hpc
    cases hdx : pc - a.length with
    | zero =>
        have cEq : cmd = c := by simpa [hdx] using tail
        subst c
        have pos : pc = a.length := by omega
        refine ⟨[], [], S, τ, e, slot, a.length, ?_, ?_, ?_⟩
        · simpa [layout]
        · rw [layout]
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero]
        · simpa using pos
    | succ d => simp only [hdx, List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at tail

/-- Every numeric-fact command emitted by a source expression has a source
    expression as its origin. -/
theorem expr_numerischHerkunft (tree : Expr scope type) : ∀ slot,
    NumerischHerkunft (expr slot tree).code := by
  refine @Expr.rec scope
    (fun _ tree => ∀ slot, NumerischHerkunft (expr slot tree).code)
    (fun types items => ∀ slot, NumerischHerkunft (itemCode slot items).code)
    (fun _ types items => ∀ slot, NumerischHerkunft (labeledCode slot items).code)
    (fun type payload => ∀ slot, NumerischHerkunft (caseCode slot payload).code)
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree
  case lit =>
    intro value slot
    exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case binary =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact herkunft_append (leftIH slot) (rightIH (slot + 1))
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case trueLit =>
    intro slot
    exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case falseLit =>
    intro slot
    exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case «variable» =>
    intros
    rename_i ref visible ordinary slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case negativeLit =>
    intro value slot
    exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case neg =>
    intros
    rename_i operand ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case not =>
    intros
    rename_i operand ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case div =>
    intros
    rename_i left right nonzero leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact herkunft_append (leftIH slot) (rightIH (slot + 1))
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case compare =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact herkunft_append (leftIH slot) (rightIH (slot + 1))
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case logic =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · apply herkunft_append
      · exact leftIH slot
      · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
    · exact rightIH slot
  case arrayValue =>
    intros
    rename_i principal fits items ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case arrayIndex =>
    intros
    rename_i base index lower upper baseIH indexIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact herkunft_append_num
      (herkunft_append (baseIH slot) (indexIH (slot + 1)))
      (by simp only [IstAusdruckskopf])
      (Expr.arrayIndex base index lower upper) slot rfl
  case tupleValue =>
    intros
    rename_i firstIH secondIH tailIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · apply herkunft_append
      · exact herkunft_append (firstIH slot) (secondIH (slot + 1))
      · exact tailIH (slot + 2)
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case tupleField =>
    intros
    rename_i base index ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case recordValue =>
    intros
    rename_i ref items fields fits ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case recordField =>
    intros
    rename_i base field index written ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case variantValue =>
    intros
    rename_i ref label index written ordinary available payload ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact ih slot
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case textLiteral =>
    intro decoded slot
    exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case textConcat =>
    intros
    rename_i a b left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact herkunft_append (leftIH slot) (rightIH (slot + 1))
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case textIndex =>
    intros
    rename_i base offset baseIH offsetIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact herkunft_append_num
      (herkunft_append (baseIH slot) (offsetIH (slot + 1)))
      (by simp only [IstAusdruckskopf])
      (Expr.textIndex base offset) slot rfl
  case substring =>
    intros
    rename_i base first last baseIH firstIH lastIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact herkunft_append_num
      (herkunft_append (herkunft_append (baseIH slot) (firstIH (slot + 1))) (lastIH (slot + 2)))
      (by simp only [IstAusdruckskopf])
      (Expr.substring base first last) slot rfl
  case textLength =>
    intros
    rename_i base ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact herkunft_append_num (ih slot)
      (by simp only [IstAusdruckskopf])
      (Expr.textLength base) slot rfl
  case optionIsSome =>
    intros
    rename_i ref visible ordinary slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply herkunft_append
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
    · exact herkunft_nonnum _ (by simp only [IstAusdruckskopf])
  case itemsEmpty =>
    intro slot
    exact herkunft_nil
  case itemsNext =>
    intros
    rename_i head tail headIH tailIH slot
    simp only [itemCode, Fragment.anhaengen]
    exact herkunft_append (headIH slot) (tailIH (slot + 1))
  case labeledEmpty =>
    intro slot
    exact herkunft_nil
  case labeledNext =>
    intros
    rename_i label head tail headIH tailIH slot
    simp only [labeledCode, Fragment.anhaengen]
    exact herkunft_append (headIH slot) (tailIH (slot + 1))
  case payloadNullary =>
    intro parens slot
    exact herkunft_nil
  case payloadValue =>
    intros
    rename_i payload ih slot
    simpa only [caseCode] using ih slot

theorem NumerischHerkunft.nil : NumerischHerkunft [] := herkunft_nil

theorem NumerischHerkunft.append {a b : List Befehl}
    (ha : NumerischHerkunft a) (hb : NumerischHerkunft b) : NumerischHerkunft (a ++ b) :=
  herkunft_append ha hb

theorem NumerischHerkunft.ausdruck (tree : Expr scope type) (slot : Nat) :
    NumerischHerkunft (expr slot tree).code := expr_numerischHerkunft tree slot

theorem NumerischHerkunft.einzeln (b : Befehl) (h : IstAusdruckskopf b = false) :
    NumerischHerkunft [b] := herkunft_nonnum b h

end Gabbro.Core.Ast.InternalState
