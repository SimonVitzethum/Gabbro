/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/ZielAusserhalbSpannen.lean
  Subject:   Static jump targets relative to the program-wide span table. A jump
             emitted from inside an expression span stays inside that span;
             the program-wide no-interior-target clause is reduced to the
             statement-command case. No definition, model or pinned statement
             changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanEigenschaften
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielGrenze
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A jump whose source lies in an expression span stays in that span: its
    target is at least the span start and at most the span end. This is the
    table-version of `expr_zieleBeschraenkt`, lifted from an isolated
    expression to its absolute position in the whole program. -/
theorem exprSpans_zielBleibtInSpanne (u : Ast.Unit) :
    ∀ pair ∈ exprSpans u, ∀ (i : Nat) (cmd : Befehl) (t : Nat),
      (spanProgramm u).code[i]? = some cmd →
      t ∈ schnittSprungZiele cmd i →
      pair.1 ≤ i ∧ i < pair.2 →
      pair.1 ≤ t ∧ t ≤ pair.2 := by
  intro pair hp i cmd t lookup ht hinside
  obtain ⟨before, after, S, τ, e, slot, hcode, hpre, hstop⟩ :=
    exprSpans_beleg u pair hp
  let ec := (expr slot e).code
  have ha : before.length = pair.1 := hpre.symm
  have hb : pair.2 = before.length + ec.length := by
    rw [hstop, hpre.symm]
  have hiRel : before.length ≤ i ∧ i - before.length < ec.length := by
    rw [ha]
    exact ⟨hinside.1, by rw [hb] at hinside; omega⟩
  have inExpr : ec[i - before.length]? = some cmd := by
    have hlookup := lookup
    rw [hcode, List.append_assoc] at hlookup
    rw [List.getElem?_append_right hiRel.1] at hlookup
    rw [List.getElem?_append_left hiRel.2] at hlookup
    exact hlookup
  have bound := expr_zieleBeschraenkt slot e (i - before.length) cmd inExpr
  have iEq : i = before.length + (i - before.length) := by omega
  have hge : before.length ≤ t := by
    apply schnittSprungZiele_ge bound.2
    exact iEq ▸ ht
  have ht0 : t - before.length ∈ schnittSprungZiele cmd (i - before.length) := by
    apply schnittSprungZiele_verschoben_zurueck bound.2
    rw [Nat.add_sub_of_le hge]
    exact iEq ▸ ht
  have hle0 := bound.1 (t - before.length) ht0
  rw [← ha, hb]
  constructor <;> omega

end Gabbro.Core.Ast.InternalState
