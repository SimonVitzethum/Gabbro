module

public import Core.Ast.LowLevel.Accel.Raytrace.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

theorem rtMemoryIsolation : RtMemoryIsolationAussage := by
  refine ⟨?_, accelErasure, accelErasureKeeps⟩
  intro state tlas geom isClosest result mask handler next outcome heval hchan
  simp only [evaluateTrace] at heval
  cases hAdm : traceAdmissible state tlas with
  | false =>
      simp only [eq_self_iff_true, hAdm, if_true] at heval
      cases heval
      simp only [RtOutcome.channel] at hchan
      cases hchan
  | true =>
      have hCond : (traceAdmissible state tlas = false) = False := by
        simp only [hAdm, reduceCtorEq]
      simp only [eq_self_iff_true, hCond, if_false] at heval
      have hHeld : regionsHeld state = true := by
        have hmem := (traceAdmissible_iff state tlas).1 hAdm
        exact hmem.2.2.2
      cases hGet : state.geoms[geom]? with
      | none =>
          simp only [hGet] at heval
          cases heval
          simp only [RtOutcome.channel] at hchan
          cases hchan
      | some decl =>
          simp only [hGet] at heval
          cases hBody : (if isClosest then decl.closest else decl.anyHit) with
          | none =>
              simp only [hBody] at heval
              cases heval
              simp only [RtOutcome.channel] at hchan
              cases hchan
          | some body =>
              simp only [hBody] at heval
              cases hex : executeHit state geom body isClosest result handler with
              | none =>
                  simp only [hex] at heval
                  cases heval
              | some res =>
                  simp only [hex] at heval
                  rcases res with ⟨mid, out⟩
                  cases hch : out.channel with
                  | some _ =>
                      simp only [hch] at heval
                      cases heval
                      rw [hch] at hchan
                      cases hchan
                  | none =>
                      simp only [hch] at heval
                      refine ⟨hHeld, ?_, ?_⟩
                      · intro region hReg
                        simp only [traceWrittenRegions, List.mem_range] at hReg
                        exact hReg
                      · intro region hReg
                        simp only [traceReadRegions, List.mem_range] at hReg
                        exact hReg

theorem rtCompletion : RtCompletionAussage := by
  intro state tlas handler next g heval
  simp only [evaluateTraceCompletion] at heval
  cases hfind : state.dispatch.submitted.find? (fun entry => entry.device == tlas) with
  | none =>
      simp only [hfind] at heval
      cases heval
  | some found =>
      simp only [hfind] at heval
      by_cases hready : state.dispatch.completionAnswer = true ∧
          state.dispatch.fenceValue ≥ found.fence
      · simp only [if_pos hready] at heval
        cases heval
        have hmem : found ∈ state.dispatch.submitted :=
          List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some
          (p := fun e : DispatchEntry => e.device == tlas) hfind
        have hfst : found.device = tlas := beq_iff_eq.mp hpred
        refine ⟨found, hmem, hfst, rfl, hready.2, ?_⟩
        exact List.Mem.head _
      · simp only [hready] at heval
        by_cases hb : state.dispatch.budget = 0
        · simp only [hb] at heval
          cases heval
        · simp only [hb] at heval
          cases heval

theorem rtBudget : RtBudgetAussage := by
  intro state tlas handler next hbudget hsome hanswer heval
  simp only [evaluateTraceCompletion] at heval
  cases hfind : state.dispatch.submitted.find? (fun entry => entry.device == tlas) with
  | none =>
      simp only [hfind] at heval
      cases heval
      exact rfl
  | some entry =>
      simp only [hfind] at heval
      have hready : ¬ (state.dispatch.completionAnswer = true ∧
          state.dispatch.fenceValue ≥ entry.fence) := by
        intro h
        rw [h.1] at hanswer
        cases hanswer
      have hcond : (state.dispatch.completionAnswer = true ∧
        state.dispatch.fenceValue ≥ entry.fence) = False := by
        simp only [hready, reduceCtorEq]
      simp only [eq_self_iff_true, hcond, if_false, hbudget, if_true] at heval
      cases heval
      rfl

end Gabbro.Core.Ast.LowLevel.Raytracing
