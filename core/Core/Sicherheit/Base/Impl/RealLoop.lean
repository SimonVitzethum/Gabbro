module

public import Core.Sicherheit.Base.Impl.ForRange

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! A checked program whose range loop really iterates. The invariant assignment is trivial; the
    counter variant of the range loop is the generic descent theorem. The witness body contains a
    statement, and the written run holds range frames at two successive indices. -/

/-- An empty argument list fits an empty parameter list. -/
theorem fitTypes_empty_mapped :
    fitTypes [] (List.map (fun a : TypedExpr [] => a.1) []).reverse = true := by rfl

theorem fitTypes_empty_fst :
    fitTypes [] (List.map (fun a : TypedExpr [] => a.fst) []).reverse = true := by rfl

/-- The invariant assignment of the iterated witness. -/
def witnessInvs : (l : LoopSite) → LoopInv l := fun _ _ => True

theorem branchCallResolves : directCallResolves witnessFunctions branchCall = true := by
  simp only [directCallResolves, findFunction, witnessFunctions, List.find?, witnessName_beq,
    if_pos, callArgsFit, callee, fitTypes, List.map_nil, List.reverse_nil, branchCall,
    witnessDirectName, witnessOrdinary]

theorem witnessCallResolves : directCallResolves witnessFunctions witnessCall = true := by
  simp only [directCallResolves, findFunction, witnessFunctions, List.find?, witnessName_beq,
    if_pos, callArgsFit, callee, fitTypes, List.map_nil, List.reverse_nil, witnessCall,
    witnessDirectName, witnessOrdinary]

theorem witnessBCoreChecked : BCoreChecked witnessFunctions := by
  refine ⟨witnessInvs, ?_, ?_, ?_, ?_, ?_⟩
  · intro fn hmem
    simp only [witnessFunctions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [callee, calleeBody, calleeBodyBlock, BBraced.breakLabelsOk,
        BBlock.breakLabelsOk, BStmt.breakLabelsOk, BCore.breakLabelsOk, List.any_nil,
        Bool.and_true, Bool.true_and, Bool.or_false, Bool.true_or, Bool.false_or, Bool.or_true]
    · simp only [mainFn, witnessBlock, witnessRange, witnessAfterRange, witnessForever,
        rangeBody, rangeBodyBlock, branchBody, branchBodyBlock, BBraced.breakLabelsOk,
        BBlock.breakLabelsOk, BStmt.breakLabelsOk, BCore.breakLabelsOk, witnessName_beq,
        List.any_cons, List.any_nil, Bool.and_true, Bool.true_and, Bool.or_false, Bool.true_or, Bool.false_or, Bool.or_true]
  · intro fn hmem
    simp only [witnessFunctions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [callee, calleeBody, calleeBodyBlock, BBraced.callsResolved,
        BBlock.callsResolved, BStmt.callsResolved, BCore.callsResolved, Bool.and_true, Bool.true_and, Bool.or_false, Bool.true_or, Bool.false_or, Bool.or_true]
    · simp only [mainFn, witnessBlock, witnessRange, witnessAfterRange, witnessForever,
        rangeBody, rangeBodyBlock, branchBody, branchBodyBlock, BBraced.callsResolved,
        BBlock.callsResolved, BStmt.callsResolved, BCore.callsResolved, directCallResolves,
        branchCallResolves, witnessCallResolves, callee, branchCall, witnessCall,
        findFunction, witnessFunctions, witnessName_beq, List.find?, if_pos, callArgsFit,
        fitTypes, List.map_nil, List.reverse_nil, witnessDirectName, Bool.and_true, Bool.true_and, Bool.or_false, Bool.true_or,
        Bool.false_or, Bool.or_true]
      change fitTypes [] [] = true
      rfl
  · intro fn hmem occ hocc
    simp only [witnessFunctions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [callee, calleeBody, calleeBodyBlock, BFunction.loopSites, BBraced.loops,
        BBlock.loops, BStmt.loops, BCore.loops, List.mem_singleton] at hocc
      cases hocc
    · simp only [mainFn, witnessBlock, witnessRange, witnessAfterRange, witnessForever,
        rangeBody, rangeBodyBlock, branchBody, branchBodyBlock, BFunction.loopSites,
        BBraced.loops, BBlock.loops, BStmt.loops, BCore.loops, List.mem_cons,
        List.mem_singleton, List.append_nil, List.nil_append] at hocc
      rcases hocc with rfl | hremaining
      · constructor
        · intro env _hencl
          trivial
        · exact forRangeLoopVC witnessFunctions witnessInvs witnessName witnessOrdinary
            (Expr.lit 0 : Expr [] (.int 0 0)) (Expr.lit 2 : Expr [] (.int 2 2))
            (by simp only [Expr.static]) (by simp only [Expr.static]) rangeBody []
      · cases hremaining
  · intro fn hmem site hsite
    simp only [witnessFunctions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      simp only [BFunction.indirectSites, BBraced.indirectCalls, BBlock.indirectCalls,
        BStmt.indirectCalls, BCore.indirectCalls, callee, calleeBody, calleeBodyBlock,
        mainFn, witnessBlock, witnessRange, witnessAfterRange, witnessForever, rangeBody,
        rangeBodyBlock, branchBody, branchBodyBlock, List.mem_cons, List.mem_singleton,
        List.append_nil, List.nil_append] at hsite <;> cases hsite
  · intro fn hmem site hsite
    exact divisionVC_all witnessInvs site

/-- A checked program with a nonempty range body and two successive descending iterations. -/
def WitnessCheckedRealLoopAussage : Prop :=
  ∃ functions : List BFunction, BCoreChecked functions ∧
    HasForLoopFrame 2 1 c1.rest ∧ HasForLoopFrame 2 2 c10.rest ∧
    forLoopRemaining 2 2 < forLoopRemaining 2 1 ∧
    rangeBodyBlock ≠ BBlock.done

theorem witnessCheckedRealLoop_erfuellbar : WitnessCheckedRealLoopAussage := by
  refine ⟨witnessFunctions, witnessBCoreChecked, ?_, ?_, ?_, ?_⟩
  · simp only [c1, c10, rangeRest, belowLoop, restAfterRange, mk, bracedRange, bracedFor,
      loopFrame, HasForLoopFrame, false_or, true_and, true_or]
  · simp only [c1, c10, rangeRest, belowLoop, restAfterRange, mk, bracedRange, bracedFor,
      loopFrame, HasForLoopFrame, false_or, true_and, true_or]
  · simp only [forLoopRemaining]
    omega
  · intro h
    cases h

end Gabbro.Core.Base.Impl

end
