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


private theorem idA_beq_A : (idA.val == idA.val) = true := by rfl
private theorem idB_beq_B : (idB.val == idB.val) = true := by rfl
private theorem idC_beq_C : (idC.val == idC.val) = true := by rfl
private theorem idD_beq_D : (idD.val == idD.val) = true := by rfl
private theorem idE_beq_E : (idE.val == idE.val) = true := by rfl
private theorem idF_beq_F : (idF.val == idF.val) = true := by rfl

private theorem idA_beq_B : (idA.val == idB.val) = false := by rfl
private theorem idA_beq_C : (idA.val == idC.val) = false := by rfl
private theorem idA_beq_D : (idA.val == idD.val) = false := by rfl
private theorem idA_beq_E : (idA.val == idE.val) = false := by rfl
private theorem idA_beq_F : (idA.val == idF.val) = false := by rfl
private theorem idB_beq_A : (idB.val == idA.val) = false := by rfl
private theorem idB_beq_C : (idB.val == idC.val) = false := by rfl
private theorem idB_beq_D : (idB.val == idD.val) = false := by rfl
private theorem idB_beq_E : (idB.val == idE.val) = false := by rfl
private theorem idB_beq_F : (idB.val == idF.val) = false := by rfl
private theorem idC_beq_A : (idC.val == idA.val) = false := by rfl
private theorem idC_beq_B : (idC.val == idB.val) = false := by rfl
private theorem idC_beq_D : (idC.val == idD.val) = false := by rfl
private theorem idC_beq_E : (idC.val == idE.val) = false := by rfl
private theorem idC_beq_F : (idC.val == idF.val) = false := by rfl
private theorem idD_beq_A : (idD.val == idA.val) = false := by rfl
private theorem idD_beq_B : (idD.val == idB.val) = false := by rfl
private theorem idD_beq_C : (idD.val == idC.val) = false := by rfl
private theorem idD_beq_E : (idD.val == idE.val) = false := by rfl
private theorem idD_beq_F : (idD.val == idF.val) = false := by rfl
private theorem idE_beq_A : (idE.val == idA.val) = false := by rfl
private theorem idE_beq_B : (idE.val == idB.val) = false := by rfl
private theorem idE_beq_C : (idE.val == idC.val) = false := by rfl
private theorem idE_beq_D : (idE.val == idD.val) = false := by rfl
private theorem idE_beq_F : (idE.val == idF.val) = false := by rfl
private theorem idF_beq_A : (idF.val == idA.val) = false := by rfl
private theorem idF_beq_B : (idF.val == idB.val) = false := by rfl
private theorem idF_beq_C : (idF.val == idC.val) = false := by rfl
private theorem idF_beq_D : (idF.val == idD.val) = false := by rfl
private theorem idF_beq_E : (idF.val == idE.val) = false := by rfl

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
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem mmaSparse_satisfiable : ∃ tree : CellTree .mmaSparse, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idA, .sparseTile 1 1 [(0, 0, 1)]) ::
      (idB, .sparseTile 1 1 [(0, 0, 1)]) ::
      (idC, .tile [[0]]) :: [] }
  refine ⟨.mmaSparse 1 1 1 .i8 idA idB idC idE idE, s, ?_⟩
  simp only [s, cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem intersectBox_satisfiable : ∃ tree : CellTree .intersectBox, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  refine ⟨.intersectBox idD idE idC idE, cellWitnessState, ?_⟩
  simp only [cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem intersectTriangle_satisfiable : ∃ tree : CellTree .intersectTriangle, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idB, .triangle [0, 0] [1, 0] [0, 1]) ::
      (idE, .vec [0, 0, 0, 0, 0, 0]) :: [] }
  refine ⟨.intersectTriangle idB idE idC idE, s, ?_⟩
  simp only [s, cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem traverse_satisfiable : ∃ tree : CellTree .traverse, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idA, .hitList [.bvhNode [0, 0, 0] [1, 1, 1] 0 7]) ::
      (idE, .vec [0, 0, 0, 0, 0, 0]) ::
      (idB, .sampler 0) :: [] }
  refine ⟨.traverse idA idE idB idC idE, { s with bytes := (idA, [0, 0, 0, 1, 1, 1]) :: s.bytes }, ?_⟩
  simp only [s, cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem reorder_satisfiable : ∃ tree : CellTree .reorder, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idA, .vec [1]) :: (idB, .hitList [.hit 0 7]) :: [] }
  refine ⟨.reorder idA idB idC idE, s, ?_⟩
  simp only [s, List.length_cons, List.length_nil, Nat.reduceEqDiff, cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem sample_satisfiable : ∃ tree : CellTree .sample, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idF, .texture 1 1 [1]) ::
      (idA, .coords [0, 0]) :: (idB, .sampler 0) :: [] }
  refine ⟨.sample idF idA idB idC idE, s, ?_⟩
  simp only [s, cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

theorem gather_satisfiable : ∃ tree : CellTree .gather, ∃ s : CellState,
    (cellEvaluate tree s).isSome = true := by
  let s : CellState := { cellWitnessState with
    values := (idF, .texture 1 1 [1]) :: (idA, .coords [0, 0]) :: [] }
  refine ⟨.gather idF idA idC idE, s, ?_⟩
  simp only [s, cellEvaluate, cellValue, cellBytes, cellHandleValid, cellWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    idA_beq_A, idB_beq_B, idC_beq_C, idD_beq_D, idE_beq_E, idF_beq_F,
    idA_beq_B, idA_beq_C, idA_beq_D, idA_beq_E, idA_beq_F,
    idB_beq_A, idB_beq_C, idB_beq_D, idB_beq_E, idB_beq_F,
    idC_beq_A, idC_beq_B, idC_beq_D, idC_beq_E, idC_beq_F,
    idD_beq_A, idD_beq_B, idD_beq_C, idD_beq_E, idD_beq_F,
    idE_beq_A, idE_beq_B, idE_beq_C, idE_beq_D, idE_beq_F,
    idF_beq_A, idF_beq_B, idF_beq_C, idF_beq_D, idF_beq_E]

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
