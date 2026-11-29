/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/ProgrammSchnittZielGutWiderlegung.lean
  Subject:   The program-wide safe-jump-target claim is false. A `forever` loop at
             the head of an `ite` branch sends its back edge to the instruction
             right after the condition's statement-level conditional jump. That
             position is neither the end of an expression span nor reached from
             a statement command, because the preceding command is the
             expression-classified conditional jump. No definition, model or
             pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielGutBasis
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.Anweisungsbefehl
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A unit whose `main` body is `if true { forever {} } {}`. -/
def iteForeverUnit : Ast.Unit :=
  let cond : Expr [] .bool := Expr.trueLit
  let pass : BracedBlock none [] := BracedBlock.braces Block.done
  let yes : BracedBlock none [] := BracedBlock.braces (Block.step (Stmt.forever none pass) Block.done)
  let no : BracedBlock none [] := BracedBlock.braces Block.done
  let body : BracedBlock none [] := BracedBlock.braces (Block.step (Stmt.ite cond yes no) Block.done)
  let entry : Decl [] [] := Decl.function mainName mainName_direct [] none
    (by intro t mem; cases mem) none body List.nodup_nil (by intro h; cases h) none
  ⟨[], UnitBody.step entry UnitBody.done⟩

abbrev iteForeverCode : List Befehl := (fragment .unit iteForeverUnit).code

private theorem code_letzte_springeWenn : iteForeverCode[2]? =
    some (Befehl.springeWenn 0 false 5) := by
  rfl

private theorem code_zurueck : iteForeverCode[4]? = some (Befehl.zurueckSprung 1) := by
  rfl

private theorem code_kopf : ∃ b, iteForeverCode[0]? = some b ∧ IstAnweisungsbefehl b = true := by
  have mapped : (iteForeverCode[0]?).map IstAnweisungsbefehl = some true := by rfl
  exact Option.map_eq_some_iff.mp mapped

private theorem ausdruck_code_positiv : ∀ (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat),
    0 < (expr slot e).code.length := by
  intro S τ e
  refine @Expr.rec S
    (fun _ t => ∀ slot : Nat, 0 < (expr slot t).code.length)
    (fun _ _ => ∀ slot : Nat, True)
    (fun _ _ _ => ∀ slot : Nat, True)
    (fun _ _ => ∀ slot : Nat, True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    τ e
  all_goals
    try intros
    try simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen,
      Fragment.einzel, Fragment.leer, List.length_append, List.length_cons,
      List.length_nil]
    try omega

/-- The target `3` of the back edge is not the end of an expression span of the code. -/
private theorem kein_spanne_ende_3
    (before after : List Befehl) (S : Scope) (τ : Ty .value) (e : Expr S τ) (slot : Nat)
    (layout : iteForeverCode = before ++ (expr slot e).code ++ after)
    (eq3 : 3 = before.length + (expr slot e).code.length) : False := by
  have hpos : 0 < (expr slot e).code.length := ausdruck_code_positiv S τ e slot
  have hfälle : before.length = 0 ∨ before.length = 1 ∨ before.length = 2 := by omega
  rcases hfälle with h0 | h1 | h2
  · rcases code_kopf with ⟨b, hb0, istAn⟩
    have hnil : before = [] := List.length_eq_zero_iff.mp h0
    have hbexpr : (expr slot e).code[0]? = some b := by
      rw [layout] at hb0
      rw [hnil, List.nil_append] at hb0
      rw [List.getElem?_append_left hpos] at hb0
      exact hb0
    have keinAn := ausdruck_keinAnweisungsbefehl slot e 0 b hbexpr
    rw [istAn] at keinAn
    cases keinAn
  · have hmem : iteForeverCode[2]? = some (Befehl.springeWenn 0 false 5) := code_letzte_springeWenn
    rw [layout] at hmem
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at hmem
    rw [List.getElem?_append_right (by omega)] at hmem
    have hi : (expr slot e).code[1]? = some (Befehl.springeWenn 0 false 5) := by
      simpa only [h1, Nat.reduceSub] using hmem
    have bound := expr_zieleBeschraenkt slot e 1 (Befehl.springeWenn 0 false 5) hi
    have ht : 6 ∈ schnittSprungZiele (Befehl.springeWenn 0 false 5) 1 := by
      simp only [schnittSprungZiele, List.mem_singleton]
    have hle := bound.1 6 ht
    omega
  · have hmem : iteForeverCode[2]? = some (Befehl.springeWenn 0 false 5) := code_letzte_springeWenn
    rw [layout] at hmem
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at hmem
    rw [List.getElem?_append_right (by omega)] at hmem
    have hi : (expr slot e).code[0]? = some (Befehl.springeWenn 0 false 5) := by
      simpa only [h2, Nat.reduceSub] using hmem
    have bound := expr_zieleBeschraenkt slot e 0 (Befehl.springeWenn 0 false 5) hi
    have ht : 5 ∈ schnittSprungZiele (Befehl.springeWenn 0 false 5) 0 := by
      simp only [schnittSprungZiele, List.mem_singleton]
    have hle := bound.1 5 ht
    omega

/-- Refutation of the program-wide claim. -/
theorem programmSchnittZielGut_widerlegt :
    ¬ ∀ u : Ast.Unit, schnittZielGut (fragment .unit u).code := by
  intro h
  have hg := h iteForeverUnit
  unfold schnittZielGut at hg
  have at4 : iteForeverCode[4]? = some (Befehl.zurueckSprung 1) := code_zurueck
  have ht : 3 ∈ schnittSprungZiele (Befehl.zurueckSprung 1) 4 := by
    simp only [schnittSprungZiele, List.mem_singleton]
  have good := hg.2 4 (Befehl.zurueckSprung 1) at4 3 ht
  rcases good with span | null | pred
  · rcases span with ⟨before, after, S, τ, e, slot, layout, eq3⟩
    exact kein_spanne_ende_3 before after S τ e slot layout eq3
  · omega
  · rcases pred with ⟨prev, atPrev, istAn⟩
    have atPrev2 : iteForeverCode[2]? = some prev := by
      simpa only [Nat.reduceSub] using atPrev
    have eq : prev = Befehl.springeWenn 0 false 5 :=
      Option.some.inj (atPrev2.symm.trans code_letzte_springeWenn)
    subst prev
    simp only [IstAnweisungsbefehl, IstAusdrucksbefehl, Bool.not_true] at istAn
    cases istAn

end Gabbro.Core.Ast.InternalState
