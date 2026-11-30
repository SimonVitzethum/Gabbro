module

public import Core.Ast.LowLevel.Cell.Proofs.Sat
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Waechter

private theorem cellDerivesSymbols {form : CellForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : CellTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

private theorem cellDerivesTerminals {form : CellForm} {tree : CellTree form}
    (ts : List LocatedToken) (prod : tree.production (ts.map LocatedToken.value)) :
    Derives (tokenGrammar (fun tokens (t : CellTree form) => t.production tokens)) tree ts := by
  refine Derives.production (symbols := ts.map Symbol.terminal) ?_ ?_
  · exact ⟨ts, rfl, prod⟩
  · exact cellDerivesSymbols ts

private theorem cellParseOf {form : CellForm} {text : RawText} {tree : CellTree form}
    {pieces : List Piece} (lex : Lexed text pieces)
    (prod : tree.production (canonicalTokens pieces)) : CellParse text tree := by
  refine ⟨True.intro, pieces, lex, ?_⟩
  exact cellDerivesTerminals (semanticTokens pieces) prod

private theorem cellTreeParsePrint {form : CellForm} (tree : CellTree form)
    (prod : tree.production (tree.printPieces.map PrintedToken.value)) :
    CellParse tree.print tree := by
  obtain ⟨pieces, lex, aligned⟩ := PrintedToken.renderLexed 0 tree.printPieces
  apply cellParseOf (text := tree.print) (tree := tree) lex
  rw [aligned]
  exact prod

theorem cellSyntax : CellSyntaxAussage := by
  intro form tree
  refine ⟨CellTree.printTokens tree, ?_⟩
  exact cellTreeParsePrint tree (CellTree.printTokens tree)

theorem cellOrigin : CellOriginAussage := by
  intro form tree
  rfl

theorem cellMeaning : CellMeaningAussage := by
  intro form tree s
  exact cellEvaluate_eq_spec tree s

theorem cellTotal : CellTotalAussage := by
  intro form tree s
  exact (cellEvaluate_total tree s).symm

theorem cellApplyProof : CellApplyAussage := by
  intro form tree s value specified
  exact cellApply_result tree s value specified

theorem cellEffectProof : CellEffectAussage := by
  intro form tree s
  exact cellApply_effect tree s

theorem cellPurity : CellPurityAussage := by
  refine ⟨cellApplyProof, cellEffectProof, ?_⟩
  intro form tree s
  cases h : cellEvaluate tree s with
  | none =>
      rw [cellApply, h]
      exact ⟨rfl, rfl, fun _ => rfl⟩
  | some value =>
      rw [cellApply, h]
      exact ⟨rfl, rfl, fun impossible => by cases impossible⟩

theorem cellElse : CellElseAussage := by
  intro form tree s h
  rw [cellApply, h]

theorem cellRefinement : CellRefinementAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C i j k
    exact mmaAt_eq_sum A B C i j k
  · intro m n entries
    rfl
  · intro Bits Modell m A B C i j k
    exact mmaIeee_eq_sum m A B C i j k
  · intro lo hi o d
    rfl
  · intro a b c o d
    rfl
  · intro nodes o d mode
    rfl
  · intro keys hits h
    exact reorderHits_perm keys hits h
  · intro w h data u v
    simp only [gatherTexels, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      and_self]

theorem cellAussage : CellAussage :=
  ⟨cellSyntax, cellOrigin, cellMeaning, cellTotal, cellApplyProof, cellEffectProof,
    cellPurity, cellElse, cellRefinement, cellSatisfiable⟩

def cellEntry (constructor : Lean.Name) : RegistryEntry constructor (cellSchema constructor) :=
  ⟨OriginProofs.surface cellSyntax cellOrigin cellAussage,
    ⟨cellMeaning, cellTotal⟩, ⟨cellMeaning, cellTotal⟩, cellElse, cellRefinement,
    ⟨cellPurity, cellElse⟩, cellSatisfiable⟩

def mmaEntry : RegistryEntry ``CellTree.mma (cellSchema ``CellTree.mma) :=
  cellEntry ``CellTree.mma

def mmaSparseEntry : RegistryEntry ``CellTree.mmaSparse (cellSchema ``CellTree.mmaSparse) :=
  cellEntry ``CellTree.mmaSparse

def intersectBoxEntry : RegistryEntry ``CellTree.intersectBox
    (cellSchema ``CellTree.intersectBox) := cellEntry ``CellTree.intersectBox

def intersectTriangleEntry : RegistryEntry ``CellTree.intersectTriangle
    (cellSchema ``CellTree.intersectTriangle) := cellEntry ``CellTree.intersectTriangle

def traverseEntry : RegistryEntry ``CellTree.traverse (cellSchema ``CellTree.traverse) :=
  cellEntry ``CellTree.traverse

def reorderEntry : RegistryEntry ``CellTree.reorder (cellSchema ``CellTree.reorder) :=
  cellEntry ``CellTree.reorder

def sampleEntry : RegistryEntry ``CellTree.sample (cellSchema ``CellTree.sample) :=
  cellEntry ``CellTree.sample

def gatherEntry : RegistryEntry ``CellTree.gather (cellSchema ``CellTree.gather) :=
  cellEntry ``CellTree.gather

end Gabbro.Core.Ast.LowLevel
