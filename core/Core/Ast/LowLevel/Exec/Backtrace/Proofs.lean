module

public import Core.Ast.LowLevel.Exec.Backtrace.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Backtrace

theorem backtrace_print : BacktracePrintAussage := by
  intro form tree
  cases tree <;> rfl

theorem backtrace_elaborate : BacktraceElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | backtrace into elseHandler depth =>
      cases hb : scope.buffer into with
      | none =>
          simp only [elaborateBacktrace, hb] at helab
          cases helab
      | some buffer =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateBacktrace, hb, hh] at helab
              cases helab
          | some handler =>
              simp only [elaborateBacktrace, hb, hh] at helab
              cases helab
              exact ⟨buffer, handler, hb, hh, rfl⟩

theorem backtrace_depth : BacktraceDepthAussage := by
  intro s depth values h
  have hle := walkBacktrace_length_le s s.stack (backtraceLimit s depth) values h
  constructor
  · exact Nat.le_trans hle (Nat.min_le_left depth s.stackBound)
  · exact Nat.le_trans hle (Nat.min_le_right depth s.stackBound)

theorem backtrace_no_address : BacktraceNoAddressAussage := by
  intro s depth values h
  exact walkBacktrace_named s s.stack (backtraceLimit s depth) values h

theorem backtrace_else : BacktraceElseAussage := by
  intro s buffer depth handler h
  unfold evaluateBacktrace
  simp only [h]

theorem backtrace_frame : BacktraceFrameAussage := by
  intro s buffer depth handler values h
  unfold evaluateBacktrace
  refine ⟨?_, ?_, ?_⟩
  · simp only [h]
  · exact BacktraceState.writeBuffer_self s buffer values
  · intro other hne
    exact BacktraceState.writeBuffer_other s buffer other values hne

theorem backtrace_frame_kept : BacktraceFrameKeptAussage := by
  intro op s outcome heval
  cases op with
  | backtrace buffer depth handler =>
      unfold BacktraceInstruction.evaluate at heval
      unfold evaluateBacktrace at heval
      cases h : walkBacktrace s s.stack (backtraceLimit s depth) with
      | none =>
          simp only [h] at heval
          cases heval
          exact ⟨rfl, rfl, rfl⟩
      | some values =>
          simp only [h] at heval
          cases heval
          exact ⟨rfl, rfl, rfl⟩

theorem backtrace_satisfiable : BacktraceSatisfiableAussage := by
  let code : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
  let s : BacktraceState :=
    { stack := [{ descriptor := 0, offset := 6, valid := true }]
      frameMap := [(0, code)]
      stackBound := 8 }
  let values : List FrameValue := [{ code := code, offset := 6 }]
  refine ⟨s, 4, 0, 0, values, ?_, ?_, ?_⟩
  · simp only [values, List.length_cons, List.length_nil]
  · intro v hv
    simp only [values, List.mem_singleton] at hv
    cases hv
    refine ⟨0, ?_⟩
    simp only [codeName, s, List.find?_cons, beq_self_eq_true, Option.map_some]
  · have hw : walkBacktrace s s.stack (backtraceLimit s 4) = some values := by
      change walkBacktrace s s.stack 4 = some values
      simp only [s, walkBacktrace, codeName, values, List.find?_cons,
        beq_self_eq_true, Option.map_some, Bool.true_eq_false, if_false]
    refine ⟨?_, ?_⟩
    · simp only [evaluateBacktrace, hw]
    · exact BacktraceState.writeBuffer_self s 0 values

end Gabbro.Core.Ast.LowLevel.Backtrace
