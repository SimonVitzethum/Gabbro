module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Einstiege

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

private theorem fragmentEinzelNone (b : Befehl) (c : Kontext) :
    (Fragment.einzel b).eintritte c = none := rfl

mutual

private theorem exprEintritte (slot : Nat) (e : Expr scope type) (c : Kontext) :
    (expr slot e).eintritte c = none := by
  cases e <;> simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen,
    Fragment.einzel, Fragment.leer, exprEintritte, itemCodeEintritte,
    labeledCodeEintritte, caseCodeEintritte, Option.none_or, Option.map_none]
termination_by sizeOf e
decreasing_by simp_wf; omega

private theorem itemCodeEintritte (slot : Nat) (items : ExprItems scope types) (c : Kontext) :
    (itemCode slot items).eintritte c = none := by
  cases items <;> simp only [itemCode, exprEintritte, itemCodeEintritte,
    Fragment.anhaengen, Fragment.leer, Option.none_or, Option.map_none]
termination_by sizeOf items
decreasing_by simp_wf; omega

private theorem labeledCodeEintritte (slot : Nat) (items : LabeledItems scope labels types) (c : Kontext) :
    (labeledCode slot items).eintritte c = none := by
  cases items <;> simp only [labeledCode, exprEintritte, labeledCodeEintritte,
    Fragment.anhaengen, Fragment.leer, Option.none_or, Option.map_none]
termination_by sizeOf items
decreasing_by simp_wf; omega

private theorem caseCodeEintritte (slot : Nat) (payload : CasePayload scope payload) (c : Kontext) :
    (caseCode slot payload).eintritte c = none := by
  cases payload <;> simp only [caseCode, exprEintritte, Fragment.leer, Option.none_or, Option.map_none]
termination_by sizeOf payload
decreasing_by simp_wf; omega

private theorem argsCodeEintritte (slot : Nat) (args : List (TypedExpr scope)) (c : Kontext) :
    (argsCode slot args).eintritte c = none := by
  cases args with
  | nil => rfl
  | cons value rest =>
      simp only [argsCode, Fragment.anhaengen, exprEintritte, argsCodeEintritte,
        Option.none_or, Option.map_none]

end

private theorem callCodeEintritte (call : DirectCall scope) (bind : Option (Ty .value)) (c : Kontext) :
    (callCode call bind).eintritte c = none := by
  simp only [callCode, Fragment.anhaengen, Fragment.einzel, argsCodeEintritte,
    Option.none_or, Option.map_none]

private theorem optionCodeEintritte (slot count : Nat) (value : OptionInitializer scope count) (c : Kontext) :
    (optionCode slot value).eintritte c = none := by
  cases value with
  | absent => rfl
  | present value fits =>
      simp only [optionCode, optionOperand, Fragment.anhaengen, Fragment.einzel,
        exprEintritte, Option.none_or, Option.map_none]

end Gabbro.Core.Beobachtung
