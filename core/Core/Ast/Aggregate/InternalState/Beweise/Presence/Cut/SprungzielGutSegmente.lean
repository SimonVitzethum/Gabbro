/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielGutSegmente.lean
  Subject:   Safe jump targets inside the jump-bearing statement segments: if,
             bounded while, bounded for, variant match, narrow else and direct
             call. Their control targets land right after a command that no
             expression emits, or at the end of an expression span.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielGutBasis
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem append_last {α : Type} (a : List α) (b : α) : (a ++ [b])[a.length]? = some b := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem braced_letzte (tree : BracedBlock result before) :
    ∃ prev, (bracedBlock tree).code[(bracedBlock tree).code.length - 1]? = some prev ∧
      IstAnweisungsbefehl prev = true := by
  cases tree with
  | braces body =>
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        List.length_append, List.length_singleton, Nat.add_sub_cancel_right]
      refine ⟨Befehl.blockEnde _, ?_, ?_⟩
      · exact append_last (block body).code _
      · simp only [IstAnweisungsbefehl, IstAusdrucksbefehl, Bool.not_true]

private theorem gut_nachAnweisung {code : List Befehl} {t : Nat}
    (prev : Befehl) (atPrev : code[t - 1]? = some prev) :
    schnittZielGut code → schnittZielGut code := id

theorem gut_ausdruck (slot : Nat) (tree : Expr scope type) :
    schnittZielGut (expr slot tree).code := by
  apply schnittZielGut.vonEndetAnGrenze
  · intro i b lookup t ht
    obtain ⟨before, after, S, τ, e, slot', layout, eq⟩ :=
      expr_endetAnGrenze slot tree i b lookup t ht
    rw [eq]
    have hlen : 0 < (expr slot' e).code.length := by
      revert slot'
      refine @Expr.rec scope
        (fun _ t => ∀ slot, 0 < (expr slot t).code.length)
        (fun _ t => ∀ slot, 0 ≤ (itemCode slot t).code.length)
        (fun _ _ t => ∀ slot, 0 ≤ (labeledCode slot t).code.length)
        (fun _ t => ∀ slot, 0 ≤ (caseCode slot t).code.length)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        type e slot'
      all_goals
        intros
        simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen,
          Fragment.einzel, Fragment.leer_code, List.length_append, List.length_cons,
          List.length_nil]
        omega
    omega
  · exact expr_endetAnGrenze slot tree

private theorem gut_einzelnAnweisung (b : Befehl) : schnittZielGut [b] := by
  cases b <;>
    simp only [schnittSprungZiele, List.not_mem_nil, List.mem_singleton] <;>
      try constructor
  all_goals
    intros i cmd lookup t ht
    simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
    subst cmd
    simp only [List.mem_singleton] at ht
    subst t
    simp only [IstAnweisungsbefehl, IstAusdrucksbefehl, Bool.not_true]
    omega

end Gabbro.Core.Ast.InternalState
