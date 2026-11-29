/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypAusdruck.lean
  Subject:   Typed expression evaluation with the guard-holding premise replaced by
             the expression's typing and the typed occupation of the locals it reads.
             The two text forms keep their checker bounds as explicit premises; every
             other guard follows from the elaborated expression type. No definition,
             model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.DivisionNonzero
public import Core.Ast.Semantik.Auswertung
public import Core.Ast.Semantik.Runtime.ExpressionAggregates

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- A local requirement: the slot holds exactly this typed value. -/
abbrev LadeAnforderungen := List (Nat × Dynamisch)

def Rahmen.laedt (frame : Rahmen) (reqs : LadeAnforderungen) : Prop :=
  ∀ i value, (i, value) ∈ reqs → frame.lokale[i]? = some (some value)

theorem Ausdrucksabschnitt.laedt (trace : Ausdrucksabschnitt code endPC firstSlot before after)
    (loaded : before.laedt reqs) : after.laedt reqs := by
  intro i value member
  rw [congrArg Rahmen.lokale trace.frame]
  exact loaded i value member

end Gabbro.Core.Ast.Semantik

namespace Gabbro.Core.Ast

mutual

/-- The typed values of the locals read by an expression, as slot requirements. -/
def Expr.LeseAnforderungen (env : Umgebung scope) : Expr scope type → Semantik.LadeAnforderungen
  | .variable ref _ _ => [(ref.index, (⟨type, env ref⟩ : Dynamisch))]
  | .optionIsSome (count := count) ref _ _ =>
      [(ref.index, (⟨indexOptionType count, env ref⟩ : Dynamisch))]
  | .binary _ a b | .div a b _ | .compare _ a b | .logic _ a b
  | .arrayIndex a b _ _ | .textConcat a b | .textIndex a b =>
      a.LeseAnforderungen env ++ b.LeseAnforderungen env
  | .neg a | .not a | .tupleField a _ | .recordField a _ _ _ | .textLength a =>
      a.LeseAnforderungen env
  | .substring a b c =>
      a.LeseAnforderungen env ++ b.LeseAnforderungen env ++ c.LeseAnforderungen env
  | .arrayValue items _ _ => items.LeseAnforderungen env
  | .tupleValue a b items =>
      a.LeseAnforderungen env ++ b.LeseAnforderungen env ++ items.LeseAnforderungen env
  | .recordValue _ items _ _ => items.LeseAnforderungen env
  | .variantValue _ _ _ _ _ _ payload => payload.LeseAnforderungen env
  | _ => ([] : Semantik.LadeAnforderungen)

def ExprItems.LeseAnforderungen (env : Umgebung scope) : ExprItems scope types → Semantik.LadeAnforderungen
  | .empty => ([] : Semantik.LadeAnforderungen)
  | .next head tail => head.LeseAnforderungen env ++ tail.LeseAnforderungen env

def LabeledItems.LeseAnforderungen (env : Umgebung scope) :
    LabeledItems scope labels types → Semantik.LadeAnforderungen
  | .empty => ([] : Semantik.LadeAnforderungen)
  | .next _ head tail => head.LeseAnforderungen env ++ tail.LeseAnforderungen env

def CasePayload.LeseAnforderungen (env : Umgebung scope) :
    CasePayload scope type → Semantik.LadeAnforderungen
  | .nullary _ => ([] : Semantik.LadeAnforderungen)
  | .value expression => expression.LeseAnforderungen env

/-- The checker bounds that the elaborated type does not carry: the two text index forms.
    Every other expression form is discharged from its type alone and contributes only
    the bounds of its sub-expressions. -/
def Expr.WaechterFrei (env : Umgebung scope) : Expr scope type → Prop
  | .textIndex base offset =>
      base.WaechterFrei env ∧ offset.WaechterFrei env ∧
      (if (offset.wert env).wert < 0 then (base.wert env).bytes.size
        else (offset.wert env).wert.toNat) < (base.wert env).bytes.size
  | .substring base first last =>
      base.WaechterFrei env ∧ first.WaechterFrei env ∧ last.WaechterFrei env ∧
      0 ≤ (first.wert env).wert ∧ (first.wert env).wert ≤ (last.wert env).wert ∧
      (last.wert env).wert ≤ ((base.wert env).bytes.size : Int)
  | .binary _ a b | .div a b _ | .compare _ a b | .logic _ a b
  | .arrayIndex a b _ _ | .textConcat a b =>
      a.WaechterFrei env ∧ b.WaechterFrei env
  | .neg a | .not a | .tupleField a _ | .recordField a _ _ _ | .textLength a =>
      a.WaechterFrei env
  | .arrayValue items _ _ => items.WaechterFrei env
  | .tupleValue a b items => a.WaechterFrei env ∧ b.WaechterFrei env ∧ items.WaechterFrei env
  | .recordValue _ items _ _ => items.WaechterFrei env
  | .variantValue _ _ _ _ _ _ payload => payload.WaechterFrei env
  | _ => True

def ExprItems.WaechterFrei (env : Umgebung scope) : ExprItems scope types → Prop
  | .empty => True
  | .next head tail => head.WaechterFrei env ∧ tail.WaechterFrei env

def LabeledItems.WaechterFrei (env : Umgebung scope) :
    LabeledItems scope labels types → Prop
  | .empty => True
  | .next _ head tail => head.WaechterFrei env ∧ tail.WaechterFrei env

def CasePayload.WaechterFrei (env : Umgebung scope) :
    CasePayload scope type → Prop
  | .nullary _ => True
  | .value expression => expression.WaechterFrei env

end

end Gabbro.Core.Ast

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog Semantik

/-- A typed expression walk: the guard-holding premise of `BewachterAusdruck` is gone.
    The local requirements are threaded explicitly because the expression code never
    writes locals. -/
def TypBewachter (slot : Nat) (fragment : List Befehl) (reqs : LadeAnforderungen)
    (ready result : Rahmen → Prop) : Prop :=
  ∀ (pre post : List Befehl) (before : Rahmen),
    before.pc = pre.length → before.Aktiv → before.laedt reqs → ready before →
    ∃ after, Ausdrucksabschnitt (pre ++ fragment ++ post)
      (pre.length + fragment.length) slot before after ∧ result after

abbrev TypAusdruck (env : Umgebung scope) (slot : Nat) (tree : Expr scope type) : Prop :=
  TypBewachter slot (expr slot tree).code (tree.LeseAnforderungen env) (fun _ => True)
    (TemporaryValue slot (tree.wert env))

theorem TypBewachter.leer (preserve : ∀ frame, ready frame → result frame) :
    TypBewachter slot [] reqs ready result := by
  intro pre post before position _ _ h
  exact ⟨before, .start (by simpa only [List.length_nil, Nat.add_zero] using position),
    preserve before h⟩

theorem TypBewachter.eingang {reqs : LadeAnforderungen}
    (read : TypBewachter slot code reqs ready observed)
    (admitFrame : ∀ before, stronger before → ready before) :
    TypBewachter slot code reqs stronger observed := by
  intro pre post before position running loaded stronger
  exact read pre post before position running loaded (admitFrame before stronger)

theorem TypBewachter.anhaengen
    (left : TypBewachter leftSlot leftCode reqsLeft ready between)
    (right : TypBewachter rightSlot rightCode reqsRight between result)
    (takeLeft : ∀ (frame : Rahmen), frame.laedt reqs → frame.laedt reqsLeft)
    (takeRight : ∀ (frame : Rahmen), frame.laedt reqs → frame.laedt reqsRight)
    (slotted : leftSlot ≤ rightSlot)
    (combine : ∀ middle after, between middle → result after →
      (∀ i, i < rightSlot → after.temp i = middle.temp i) → result after) :
    TypBewachter leftSlot (leftCode ++ rightCode) reqs ready result := by
  intro pre post before position running loaded entry
  obtain ⟨middle, leftTrace, intermediate⟩ :=
    left pre (rightCode ++ post) before position running (takeLeft before loaded) entry
  obtain ⟨after, rightTrace, final⟩ := right (pre ++ leftCode) post middle
    (by simpa only [List.length_append] using leftTrace.position)
    (leftTrace.aktiv running) (takeRight middle (leftTrace.laedt loaded)) intermediate
  have traceLeft : Ausdrucksabschnitt (pre ++ (leftCode ++ rightCode) ++ post)
      (pre.length + leftCode.length) leftSlot before middle := by
    simpa only [List.append_assoc] using leftTrace
  have traceRight : Ausdrucksabschnitt (pre ++ (leftCode ++ rightCode) ++ post)
      (pre.length + (leftCode ++ rightCode).length) rightSlot middle after := by
    simpa only [List.append_assoc, List.length_append, Nat.add_assoc] using rightTrace
  exact ⟨after, traceLeft.trans traceRight slotted,
    combine middle after intermediate final rightTrace.lower⟩

theorem TypBewachter.schreibe {reqs : LadeAnforderungen} (value : Rahmen → Dynamisch)
    (eval : ∀ (pre post : List Befehl) (before : Rahmen), before.pc = pre.length → before.Aktiv →
      before.laedt reqs → ready before →
      instruction.auswerten before = before.schreibe slot (some (value before)))
    (resultAt : ∀ before, ready before → result (before.schreibe slot (some (value before)))) :
    TypBewachter slot [instruction] reqs ready result := by
  intro pre post before position active loaded h
  have lookup : (pre ++ [instruction] ++ post)[before.pc]? = some instruction :=
    codeLookup_instruction position
  have step := Ausdrucksabschnitt.schreibe active lookup (eval pre post before position active loaded h)
  exact ⟨_, by simpa only [position, List.length_cons, List.length_nil] using step, resultAt before h⟩

theorem TypBewachter.wert {reqs : LadeAnforderungen} {type : Ty .value} (value : Wert type)
    (eval : ∀ (pre post : List Befehl) (before : Rahmen), before.pc = pre.length → before.Aktiv →
      before.laedt reqs → ready before →
      instruction.auswerten before = before.schreibe slot (some ⟨type, value⟩)) :
    TypBewachter slot [instruction] reqs ready (TemporaryValue slot value) :=
  .schreibe (fun _ => ⟨type, value⟩) eval (fun _ _ => Function.update_self _ _ _)

theorem TypBewachter.einOperand (operand : TypAusdruck env slot tree) (value : Wert type)
    (eval : ∀ (pre post : List Befehl) (before : Rahmen), before.pc = pre.length → before.Aktiv →
      before.laedt (tree.LeseAnforderungen env) → TemporaryValue slot (tree.wert env) before →
      instruction.auswerten before = before.schreibe slot (some ⟨type, value⟩)) :
    TypBewachter slot ((expr slot tree).code ++ [instruction])
      (tree.LeseAnforderungen env) (fun _ => True) (TemporaryValue slot value) :=
  TypBewachter.anhaengen operand (TypBewachter.wert value eval) (fun _ h => h) (fun _ h => h) (Nat.le_refl _)
    (fun _ _ _ found _ => found)

theorem TypBewachter.zweiOperanden
    (left : TypAusdruck env slot a) (right : TypAusdruck env (slot + 1) b) :
    TypBewachter slot ((expr slot a).code ++ (expr (slot + 1) b).code)
      (a.LeseAnforderungen env ++ b.LeseAnforderungen env) (fun _ => True)
      (fun frame => TemporaryValue slot (a.wert env) frame ∧
        TemporaryValue (slot + 1) (b.wert env) frame) := by
  have rightReady : TypBewachter (slot + 1) (expr (slot + 1) b).code
      (b.LeseAnforderungen env)
      (fun frame => TemporaryValue slot (a.wert env) frame ∧
        TemporaryValue (slot + 1) (b.wert env) frame)
      (TemporaryValue (slot + 1) (b.wert env)) :=
    TypBewachter.eingang right (fun _ _ => trivial)
  refine TypBewachter.anhaengen left rightReady
    (fun frame h i v mem => h i v (List.mem_append_left _ mem))
    (fun frame h i v mem => h i v (List.mem_append_right _ mem)) (Nat.le_succ _) ?_
  intro middle after first second preserve
  exact ⟨(preserve slot (Nat.lt_succ_self _)).trans first, second⟩

theorem TypBewachter.zweiOperandenWert
    (left : TypAusdruck env slot a) (right : TypAusdruck env (slot + 1) b) (value : Wert type)
    (eval : ∀ (pre post : List Befehl) (before : Rahmen), before.pc = pre.length → before.Aktiv →
      before.laedt (a.LeseAnforderungen env ++ b.LeseAnforderungen env) →
      (TemporaryValue slot (a.wert env) before ∧ TemporaryValue (slot + 1) (b.wert env) before) →
      instruction.auswerten before = before.schreibe slot (some ⟨type, value⟩)) :
    TypBewachter slot (((expr slot a).code ++ (expr (slot + 1) b).code) ++ [instruction])
      (a.LeseAnforderungen env ++ b.LeseAnforderungen env) (fun _ => True)
      (TemporaryValue slot value) :=
  TypBewachter.anhaengen (TypBewachter.zweiOperanden left right) (TypBewachter.wert value eval)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)

end Gabbro.Core.Ast.InternalState
