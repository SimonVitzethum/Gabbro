/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/Anweisungsbefehl.lean
  Subject:   Expression code emits only expression instructions. The complement
             separates statement control commands from expression spans.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielGrenze
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

def IstAusdrucksbefehl : Befehl → Bool
  | .literal .. | .binaer .. | .wahrheitswert .. | .lesen .. | .negativ ..
  | .negieren .. | .verneinen .. | .teilen .. | .vergleichen .. | .springeWenn ..
  | .baueArray .. | .liesArray .. | .baueTupel .. | .liesTupelfeld ..
  | .baueRecord .. | .liesRecordFeld .. | .baueVariante .. | .textLiteral ..
  | .textConcat .. | .textIndex .. | .substring .. | .textLength ..
  | .optionIstBesetzt .. => true
  | _ => false

def IstAnweisungsbefehl (b : Befehl) : Bool := !IstAusdrucksbefehl b

private theorem bef_nil : ∀ (i : Nat) (b : Befehl), ([] : List Befehl)[i]? = some b → IstAnweisungsbefehl b = false := by
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

private theorem bef_append {a b : List Befehl}
    (ha : ∀ (i : Nat) (cmd : Befehl), a[i]? = some cmd → IstAnweisungsbefehl cmd = false)
    (hb : ∀ (i : Nat) (cmd : Befehl), b[i]? = some cmd → IstAnweisungsbefehl cmd = false) :
    ∀ (i : Nat) (cmd : Befehl), (a ++ b)[i]? = some cmd → IstAnweisungsbefehl cmd = false := by
  intro i cmd lookup
  by_cases inside : i < a.length
  · exact ha i cmd ((List.getElem?_append_left inside).symm.trans lookup)
  · exact hb (i - a.length) cmd (by
      rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at lookup
      exact lookup)

private theorem bef_einzeln (b : Befehl) (h : IstAusdrucksbefehl b = true) :
    ∀ (i : Nat) (cmd : Befehl), [b][i]? = some cmd → IstAnweisungsbefehl cmd = false := by
  intro i cmd lookup
  cases i with
  | zero =>
      have eq : b = cmd := Option.some.inj (by simpa using lookup)
      subst cmd
      simp only [IstAnweisungsbefehl, h, Bool.not_true]
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup

private theorem bef_leer : ∀ (i : Nat) (cmd : Befehl), Fragment.leer.code[i]? = some cmd →
    IstAnweisungsbefehl cmd = false := by
  change ∀ (i : Nat) (cmd : Befehl), [][i]? = some cmd → IstAnweisungsbefehl cmd = false
  exact bef_nil

private theorem bef_ausdruck (slot : Nat) (tree : Expr scope type) :
    ∀ (i : Nat) (cmd : Befehl), (expr slot tree).code[i]? = some cmd → IstAnweisungsbefehl cmd = false := by
  refine @Expr.rec scope
    (fun _ t => ∀ slot (i : Nat) (cmd : Befehl), (expr slot t).code[i]? = some cmd → IstAnweisungsbefehl cmd = false)
    (fun _ t => ∀ slot (i : Nat) (cmd : Befehl), (itemCode slot t).code[i]? = some cmd → IstAnweisungsbefehl cmd = false)
    (fun _ _ t => ∀ slot (i : Nat) (cmd : Befehl), (labeledCode slot t).code[i]? = some cmd → IstAnweisungsbefehl cmd = false)
    (fun _ t => ∀ slot (i : Nat) (cmd : Befehl), (caseCode slot t).code[i]? = some cmd → IstAnweisungsbefehl cmd = false)
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree slot
  case lit =>
    intro value slot
    exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case binary =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact bef_append (leftIH slot) (rightIH (slot + 1))
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case trueLit =>
    intro slot
    exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case falseLit =>
    intro slot
    exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case «variable» =>
    intros
    rename_i ref visible ordinary slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case negativeLit =>
    intro value slot
    exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case neg =>
    intros
    rename_i operand ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case not =>
    intros
    rename_i operand ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case div =>
    intros
    rename_i left right nonzero leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact bef_append (leftIH slot) (rightIH (slot + 1))
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case compare =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact bef_append (leftIH slot) (rightIH (slot + 1))
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case logic =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · apply bef_append
      · exact leftIH slot
      · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
    · exact rightIH slot
  case arrayValue =>
    intros
    rename_i principal fits items ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case arrayIndex =>
    intros
    rename_i base index lower upper baseIH indexIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact bef_append
      (bef_append (baseIH slot) (indexIH (slot + 1)))
      (bef_einzeln _ (by simp only [IstAusdrucksbefehl]))
  case tupleValue =>
    intros
    rename_i firstIH secondIH tailIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · apply bef_append
      · exact bef_append (firstIH slot) (secondIH (slot + 1))
      · exact tailIH (slot + 2)
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case tupleField =>
    intros
    rename_i base index ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case recordValue =>
    intros
    rename_i ref items fields fits ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case recordField =>
    intros
    rename_i base field index written ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case variantValue =>
    intros
    rename_i ref label index written ordinary available payload ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact ih slot
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case textLiteral =>
    intro decoded slot
    exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case textConcat =>
    intros
    rename_i a b left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact bef_append (leftIH slot) (rightIH (slot + 1))
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case textIndex =>
    intros
    rename_i base offset baseIH offsetIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact bef_append
      (bef_append (baseIH slot) (offsetIH (slot + 1)))
      (bef_einzeln _ (by simp only [IstAusdrucksbefehl]))
  case substring =>
    intros
    rename_i base first last baseIH firstIH lastIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact bef_append
      (bef_append (bef_append (baseIH slot) (firstIH (slot + 1))) (lastIH (slot + 2)))
      (bef_einzeln _ (by simp only [IstAusdrucksbefehl]))
  case textLength =>
    intros
    rename_i base ih slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact bef_append_num (ih slot)
      (by simp only [IstAusdruckskopf])
      (Expr.textLength base) slot rfl
  case optionIsSome =>
    intros
    rename_i ref visible ordinary slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    apply bef_append
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
    · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
  case itemsEmpty =>
    intro slot
    exact bef_nil
  case itemsNext =>
    intros
    rename_i head tail headIH tailIH slot
    simp only [itemCode, Fragment.anhaengen]
    exact bef_append (headIH slot) (tailIH (slot + 1))
  case labeledEmpty =>
    intro slot
    exact bef_nil
  case labeledNext =>
    intros
    rename_i label head tail headIH tailIH slot
    simp only [labeledCode, Fragment.anhaengen]
    exact bef_append (headIH slot) (tailIH (slot + 1))
  case payloadNullary =>
    intro parens slot
    exact bef_nil
  case payloadValue =>
    intros
    rename_i payload ih slot
    simpa only [caseCode] using ih slot
theorem ausdruck_keinAnweisungsbefehl (slot : Nat) (tree : Expr scope type) :
    ∀ (i : Nat) (cmd : Befehl), (expr slot tree).code[i]? = some cmd → IstAnweisungsbefehl cmd = false :=
  bef_ausdruck slot tree

theorem anweisungsbefehl_keinAusdrucksinneres {code : List Befehl} {t : Nat}
    (prev : Befehl) (atPrev : code[t - 1]? = some prev)
    (istAn : IstAnweisungsbefehl prev = true) :
    ∀ (before after : List Befehl) (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat),
      code = before ++ (expr slot e).code ++ after →
      ¬ (before.length < t ∧ t < before.length + (expr slot e).code.length) := by
  intro before after S τ e slot layout inside
  have hlt : before.length ≤ t - 1 := by omega
  have hlt2 : t - 1 < before.length + (expr slot e).code.length := by omega
  have inExpr : (expr slot e).code[(t - 1) - before.length]? = some prev := by
    rw [layout, List.append_assoc, List.getElem?_append_right hlt] at atPrev
    have hlt2' : t - 1 - before.length < (expr slot e).code.length := by omega
    rw [List.getElem?_append_left hlt2'] at atPrev
    exact atPrev
  have hfalse := ausdruck_keinAnweisungsbefehl slot e ((t - 1) - before.length) prev inExpr
  rw [istAn] at hfalse
  cases hfalse

end Gabbro.Core.Ast.InternalState
