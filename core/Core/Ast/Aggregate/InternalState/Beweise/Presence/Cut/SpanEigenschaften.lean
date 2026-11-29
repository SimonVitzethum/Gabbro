/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SpanEigenschaften.lean
  Subject:   The three structural properties of the program-wide span table:
             every span is exactly one expression emission, lies inside the
             code, and spans are pairwise disjoint. No definition, model or
             pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanElaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Each recorded span [a, b) is exactly the code of the expression that
    emitted it: the whole code splits as `before ++ (expr slot e).code ++ after`
    with `a = before.length` and `b = a + (expr slot e).code.length`. -/
theorem exprSpans_beleg (u : Ast.Unit) :
    ∀ pair ∈ exprSpans u,
      ∃ (before after : List Befehl) (S : Scope) (τ : Ty .value)
        (e : Expr S τ) (slot : Nat),
        (spanProgramm u).code = before ++ (expr slot e).code ++ after ∧
        pair.1 = before.length ∧
        pair.2 = pair.1 + (expr slot e).code.length := by
  intro pair hp
  unfold exprSpans at hp
  rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
  obtain ⟨before, after, hcode, hpre, hstop⟩ := (spanProgramm u).beleg s hs
  exact ⟨before, after, s.scope, s.ty, s.tree, s.slot, hcode, hpre, hstop⟩

/-- Every recorded span lies in the code of the fragment that carries it. -/
theorem exprSpans_innen (u : Ast.Unit) :
    ∀ pair ∈ exprSpans u, pair.1 ≤ pair.2 ∧ pair.2 ≤ (spanProgramm u).code.length := by
  intro pair hp
  unfold exprSpans at hp
  rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
  exact (spanProgramm u).innen s hs

/-- The spans are pairwise disjoint and ordered: an earlier span ends no later
    than a later span begins. -/
theorem exprSpans_disj (u : Ast.Unit) :
    (exprSpans u).Pairwise (fun left right => left.2 ≤ right.1) := by
  unfold exprSpans
  exact (spanProgramm u).disj.imp (by
    intro s t h
    simpa only using h)

end Gabbro.Core.Ast.InternalState
