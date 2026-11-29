/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/Anweisungsbefehl.lean
  Subject:   Expression code emits only expression instructions; statement and
             declaration control instructions never occur inside an expression
             span. This is the local separator used by the program-wide cut.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielGrenze
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The instruction shapes that an expression can emit. A short-circuit jump
    is included: `.logic` emits one, even though a statement can emit one too. -/
def IstAusdrucksbefehl : Befehl → Bool
  | .literal .. | .binaer .. | .wahrheitswert .. | .lesen .. | .negativ ..
  | .negieren .. | .verneinen .. | .teilen .. | .vergleichen .. | .springeWenn ..
  | .baueArray .. | .liesArray .. | .baueTupel .. | .liesTupelfeld ..
  | .baueRecord .. | .liesRecordFeld .. | .baueVariante .. | .textLiteral ..
  | .textConcat .. | .textIndex .. | .substring .. | .textLength ..
  | .optionIstBesetzt .. => true
  | _ => false

/-- The complement: an instruction that no expression emits. -/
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
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
      reduceCtorEq] at lookup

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
  all_goals
    intros
    try simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    first
    | exact bef_nil
    | exact bef_leer
    | apply bef_append
      · solve_by_elim
      · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
    | apply bef_append
      · apply bef_append
        · solve_by_elim
        · solve_by_elim
      · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
    | apply bef_append
      · apply bef_append
        · apply bef_append
          · solve_by_elim
          · solve_by_elim
        · solve_by_elim
      · exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
    | exact bef_einzeln _ (by simp only [IstAusdrucksbefehl])
    | solve_by_elim

theorem ausdruck_keinAnweisungsbefehl (slot : Nat) (tree : Expr scope type) :
    ∀ (i : Nat) (cmd : Befehl), (expr slot tree).code[i]? = some cmd → IstAnweisungsbefehl cmd = false :=
  bef_ausdruck slot tree

/-- An instruction right before position `t` that no expression emits makes `t`
    a non-interior position of every expression span of the code. -/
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
