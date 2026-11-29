module

public import Core.Ast.LowLevel.Cell.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

private def cellStart (c : Char) (h : isNameStart c) : Identifier :=
  ⟨[c], ⟨c, [], rfl, h, by intro a ha; cases ha⟩⟩

private def cellLowerStart (c : Char) (lo : 'a' ≤ c) (hi : c ≤ 'z') : isNameStart c := by
  unfold isNameStart isLetter
  left
  left
  exact ⟨lo, hi⟩

private def idA : Identifier := cellStart 'a' (cellLowerStart 'a' (by decide) (by decide))
private def idB : Identifier := cellStart 'b' (cellLowerStart 'b' (by decide) (by decide))
private def idC : Identifier := cellStart 'c' (cellLowerStart 'c' (by decide) (by decide))
private def idD : Identifier := cellStart 'd' (cellLowerStart 'd' (by decide) (by decide))
private def idE : Identifier := cellStart 'e' (cellLowerStart 'e' (by decide) (by decide))
private def idF : Identifier := cellStart 'f' (cellLowerStart 'f' (by decide) (by decide))

private def cellWitnessState : CellState where
  values := [
    (idA, .tile [[1]]), (idB, .tile [[1]]), (idC, .tile [[0]]),
    (idD, .bvhNode [0, 0, 0] [1, 1, 1] 0 7),
    (idE, .vec [0, 0, 0, 0, 0, 0]),
    (idF, .texture 1 1 [1])]
  bytes := [(idD, [0, 0, 0, 1, 1, 1]), (idF, [1])]
  handles := [idA, idB, idC, idD, idE, idF]

private def cellWitnessRay : CellVec := [0, 0, 0, 0, 0, 0]

theorem mma_satisfiable : ∃ tree : CellTree .mma, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  refine ⟨.mma 1 1 1 .f16 idA idB idC idE idE, cellWitnessState, ?_⟩
  simp only [cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    Option.isSome_some]

theorem mmaSparse_satisfiable : ∃ tree : CellTree .mmaSparse, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idA, .sparseTile 1 1 [(0, 0, 1)]) ::
      (idB, .sparseTile 1 1 [(0, 0, 1)]) ::
      (idC, .tile [[0]]) :: [] }
  refine ⟨.mmaSparse 1 1 1 .i8 idA idB idC idE idE, s, ?_⟩
  simp only [cellEvaluate, cellValue, cellBytes, cellHandleValid, s,
    Option.isSome_some]

theorem intersectBox_satisfiable : ∃ tree : CellTree .intersectBox, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  refine ⟨.intersectBox idD idE idC idE, cellWitnessState, ?_⟩
  simp only [cellEvaluate, cellValue, cellHandleValid, cellWitnessState,
    boxHit, cellAxisHit, cellVecAt, rayOrigin, rayDirection, cellWitnessRay,
    CellValue.bvhNode.injEq, Option.isSome_some]

theorem intersectTriangle_satisfiable : ∃ tree : CellTree .intersectTriangle, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idB, .triangle [0, 0] [1, 0] [0, 1]) ::
      (idE, .vec [0, 0, 0, 0, 0, 0]) :: [] }
  refine ⟨.intersectTriangle idB idE idC idE, s, ?_⟩
  simp only [cellEvaluate, cellValue, cellHandleValid, s, Option.isSome_some]

theorem traverse_satisfiable : ∃ tree : CellTree .traverse, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idA, .hitList [.bvhNode [0, 0, 0] [1, 1, 1] 0 7]) ::
      (idE, .vec [0, 0, 0, 0, 0, 0]) ::
      (idB, .sampler 0) :: [] }
  refine ⟨.traverse idA idE idB idC idE, s, ?_⟩
  simp only [cellEvaluate, cellValue, cellBytes, cellHandleValid, s,
    traverseHit, firstNodeHit, boxHit, cellAxisHit, cellVecAt,
    rayOrigin, rayDirection, CellValue.bvhNode.injEq, Option.isSome_some]

theorem reorder_satisfiable : ∃ tree : CellTree .reorder, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idA, .vec [1]) :: (idB, .hitList [.hit 0 7]) :: [] }
  refine ⟨.reorder idA idB idC idE, s, ?_⟩
  simp only [cellEvaluate, cellValue, cellHandleValid, s, List.length_cons,
    List.length_nil, Nat.reduceEqDiff, decide_true, Option.isSome_some]

theorem sample_satisfiable : ∃ tree : CellTree .sample, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idF, .texture 1 1 [1]) ::
      (idA, .coords [0, 0]) :: (idB, .sampler 0) :: [] }
  refine ⟨.sample idF idA idB idC idE, s, ?_⟩
  simp only [cellEvaluate, cellValue, cellBytes, cellHandleValid, s,
    Option.isSome_some]

theorem gather_satisfiable : ∃ tree : CellTree .gather, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idF, .texture 1 1 [1]) :: (idA, .coords [0, 0]) :: [] }
  refine ⟨.gather idF idA idC idE, s, ?_⟩
  simp only [cellEvaluate, cellValue, cellBytes, cellHandleValid, s,
    Option.isSome_some]

theorem cellSatisfiable : CellSatisfiableAussage := by
  intro form
  cases form
  · exact mma_satisfiable
  · exact mmaSparse_satisfiable
  · exact intersectBox_satisfiable
  · exact intersectTriangle_satisfiable
  · exact traverse_satisfiable
  · exact reorder_satisfiable
  · exact sample_satisfiable
  · exact gather_satisfiable

end Gabbro.Core.Ast.LowLevel
