module

public import Core.Sicherheit.Base.Elab.Returns
public import Core.Sicherheit.Base.Satisfiable

@[expose] public section

noncomputable section

namespace Gabbro.Core.Ast

open Gabbro.Core.Base
open Gabbro.Core.Text

private def elabSatName : Identifier :=
  ⟨['r'], ⟨'r', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by
      intro a h
      cases h⟩⟩

private theorem elabSatOrdinary : ordinaryLocal elabSatName := by
  change elabSatName.val ≠ "true".toList ∧ elabSatName.val ≠ "false".toList ∧
    elabSatName.val ≠ "lenof".toList ∧ elabSatName.val ≠ "Some".toList ∧
    elabSatName.val ≠ "None".toList
  constructor
  · intro h
    cases h
  · constructor
    · intro h
      cases h
    · constructor
      · intro h
        cases h
      · constructor
        · intro h
          cases h
        · intro h
          cases h

private theorem elabSatDirectName : directName elabSatName := by
  change ordinaryLocal elabSatName ∧ elabSatName.val ∉
    ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"].map String.toList
  constructor
  · exact elabSatOrdinary
  · simp only [elabSatName, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h | h | h | h | h) <;> cases h

private def elabSatCall : DirectCall [] := ⟨elabSatName, elabSatDirectName, []⟩

private def elabSatIte : Stmt (some .bool) [] [] :=
  .ite Expr.falseLit (BracedBlock.braces Block.done) (BracedBlock.braces Block.done)

private def elabSatLoop : Stmt (some .bool) [] [] :=
  .whileBounded Expr.trueLit (Expr.lit 0) (by simp only [Expr.static]) (by omega)
    elabSatName (BracedBlock.braces Block.done)

private def elabSatDirectStmt : Stmt (some .bool) [] [] := .directCall elabSatCall

private def elabSatBody : Block (some .bool) [] [] :=
  .step elabSatIte (.step elabSatLoop (.step elabSatDirectStmt Block.done))

private def elabSatBraced : BracedBlock (some .bool) [] := .braces elabSatBody

private theorem elabSatTranslatable : elabSatBraced.Translatable := by
  simp only [elabSatBraced, BracedBlock.Translatable, elabSatBody, Block.Translatable,
    elabSatIte, elabSatLoop, elabSatDirectStmt, Stmt.Translatable, and_true, true_and]

private def elabSatBase : BBraced (some .bool) [] := elabSatBraced.toBase elabSatTranslatable

private def elabSatFunction : BFunction := ⟨elabSatName, [], some .bool, elabSatBase⟩

theorem elabTranslatableErfuellbar :
    ∃ b : BracedBlock (some .bool) [], b.Translatable := ⟨elabSatBraced, elabSatTranslatable⟩

theorem toBase_satisfiable :
    ∃ unit : BaseUnit, ∃ fn : BFunction,
      fn ∈ unit.functions ∧ BFunction.hasCall fn = true ∧ BFunction.hasMeasure fn = true := by
  refine ⟨{ functions := [elabSatFunction], types := [], regionTables := [], entries := [], channels := [], rowChoices := [] }, elabSatFunction, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
  · simp only [BFunction.hasCall, BBraced.has, BBlock.has, BStmt.hasCall, BCore.hasCall,
      elabSatFunction, elabSatBase, elabSatBraced, BracedBlock.toBase, elabSatBody,
      Block.toBase, elabSatIte, elabSatLoop, elabSatDirectStmt, Stmt.toBase, Bool.false_or,
      Bool.true_or, Bool.or_false, Bool.or_true]
  · simp only [BFunction.hasMeasure, BBraced.has, BBlock.has, BStmt.hasMeasure,
      BCore.hasMeasure, elabSatFunction, elabSatBase, elabSatBraced, BracedBlock.toBase,
      elabSatBody, Block.toBase, elabSatIte, elabSatLoop, elabSatDirectStmt, Stmt.toBase,
      Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true]

end Gabbro.Core.Ast
