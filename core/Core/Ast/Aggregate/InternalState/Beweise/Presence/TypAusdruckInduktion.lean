/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypAusdruckInduktion.lean
  Subject:   Induction over the expression forms and the final guard-free evaluation
             statement. No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruckAggregate

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog ExpressionAggregates

theorem typ_expr (env : Umgebung scope) (slot : Nat) (tree : Expr scope type)
    (frei : tree.WaechterFrei env) : TypAusdruck env slot tree := by
  refine @Expr.rec scope
    (fun _ tree => ∀ (slot : Nat) (frei : tree.WaechterFrei env), TypAusdruck env slot tree)
    (fun types items => ∀ slot (frei : items.WaechterFrei env),
      TypBewachter slot (itemCode slot items).code (items.LeseAnforderungen env) (fun _ => True)
        (TupleTemps slot types (items.wert env)))
    (fun _ types items => ∀ slot (frei : items.WaechterFrei env),
      TypBewachter slot (labeledCode slot items).code (items.LeseAnforderungen env) (fun _ => True)
        (TupleTemps slot types (items.wert env)))
    (fun type payload => ∀ slot (frei : payload.WaechterFrei env),
      TypBewachter slot (caseCode slot payload).code (payload.LeseAnforderungen env) (fun _ => True)
        (CaseTemp (type := type) slot (payload.wert env)))
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree slot frei
  case lit => intro value slot frei; exact typ_literal value
  case binary =>
    intros
    rename_i op left right leftIH rightIH slot frei
    exact typ_arithmetic op (leftIH slot frei.1) (rightIH (slot + 1) frei.2)
  case trueLit => intros; rename_i slot frei; exact typ_trueLit
  case falseLit => intros; rename_i slot frei; exact typ_falseLit
  case «variable» =>
    intros
    rename_i ref visible ordinary slot frei
    exact typ_variable ref visible ordinary
  case negativeLit => intro value slot frei; exact typ_negativeLit value
  case neg =>
    intros
    rename_i operand ih slot frei
    exact typ_neg (ih slot frei)
  case not =>
    intros
    rename_i operand ih slot frei
    exact typ_not (ih slot frei)
  case div =>
    intros
    rename_i left right nonzero leftIH rightIH slot frei
    exact typ_div (leftIH slot frei.1) (rightIH (slot + 1) frei.2) nonzero
  case compare =>
    intros
    rename_i op left right leftIH rightIH slot frei
    exact typ_compare op (leftIH slot frei.1) (rightIH (slot + 1) frei.2)
  case logic =>
    intros
    rename_i op left right leftIH rightIH slot frei
    exact typ_logic op (leftIH slot frei.1) (rightIH slot frei.2)
  case arrayValue =>
    intros
    rename_i principal fits ih slot frei
    exact typ_arrayValue principal fits (ih slot frei)
  case arrayIndex =>
    intros
    rename_i base index lower upper baseIH indexIH slot frei
    exact typ_arrayIndex lower upper (baseIH slot frei.1) (indexIH (slot + 1) frei.2)
  case tupleValue =>
    intros
    rename_i firstIH secondIH tailIH slot frei
    exact typ_tupleValue (firstIH slot frei.1) (secondIH (slot + 1) frei.2.1)
      (tailIH (slot + 2) frei.2.2)
  case tupleField =>
    intros
    rename_i index ih slot frei
    exact typ_tupleField (ih slot frei) index
  case recordValue =>
    intros
    rename_i ref items fields fits ih slot frei
    exact typ_recordValue ref items fields fits (ih slot frei)
  case recordField =>
    intros
    rename_i field index written ih slot frei
    exact typ_recordField (ih slot frei) field index written
  case variantValue =>
    intros
    rename_i ref label index written ordinary available payload ih slot frei
    exact typ_variantValue ref label index written ordinary available payload (ih slot frei)
  case textLiteral => intro decoded slot frei; exact typ_textLiteral decoded
  case textConcat =>
    intros
    rename_i left right leftIH rightIH slot frei
    exact typ_textConcat (leftIH slot frei.1) (rightIH (slot + 1) frei.2)
  case textIndex =>
    intros
    rename_i base offset baseIH offsetIH slot frei
    rcases frei with ⟨baseFree, offsetFree, bound⟩
    exact typ_textIndex baseFree offsetFree bound (baseIH slot baseFree) (offsetIH (slot + 1) offsetFree)
  case substring =>
    intros
    rename_i base first last baseIH firstIH lastIH slot frei
    rcases frei with ⟨baseFree, firstFree, lastFree, bound⟩
    exact typ_substring bound (baseIH slot baseFree) (firstIH (slot + 1) firstFree)
      (lastIH (slot + 2) lastFree)
  case textLength =>
    intros
    rename_i ih slot frei
    exact typ_textLength (ih slot frei)
  case optionIsSome =>
    intros
    rename_i ref visible ordinary slot frei
    exact typ_optionIsSome ref visible ordinary
  case itemsEmpty => intros; rename_i slot frei; exact typ_itemsEmpty
  case itemsNext =>
    intros
    rename_i head tail headIH tailIH slot frei
    exact typ_itemsNext (headIH slot frei.1) (tailIH (slot + 1) frei.2)
  case labeledEmpty => intros; rename_i slot frei; exact typ_labeledEmpty
  case labeledNext =>
    intros
    rename_i label head tail headIH tailIH slot frei
    exact typ_labeledNext label (headIH slot frei.1) (tailIH (slot + 1) frei.2)
  case payloadNullary => intros; rename_i parens slot frei; exact typ_payloadNullary parens
  case payloadValue =>
    intros
    rename_i ih slot frei
    exact typ_payloadValue (ih slot frei)

/-- A typed expression evaluation whose guard obligations come only from the expression
    type and the required typed locals, plus the two explicit text checker bounds. -/
theorem expr_ergebnis_typ_ohneWaechter (slot : Nat) (tree : Expr scope type)
    (env : Umgebung scope) (frame : Rahmen) (loaded : frame.laedt (tree.LeseAnforderungen env))
    (active : frame.Aktiv) (pre post : List Befehl) (entry : frame.pc = pre.length)
    (frei : tree.WaechterFrei env) :
    ∃ out, Ausdrucksabschnitt (pre ++ (expr slot tree).code ++ post)
      (pre.length + (expr slot tree).code.length) slot frame out ∧
      out.temp slot = some ⟨type, tree.wert env⟩ :=
  typ_expr env slot tree frei pre post frame entry active loaded trivial

end Gabbro.Core.Ast.InternalState
