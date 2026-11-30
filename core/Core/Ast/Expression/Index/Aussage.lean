/-
  File:      Core/Ast/Expression/Index/Aussage.lean
  Subject:   The pinned collective statement of the U2 forms. It gathers each form's jointly
             satisfiable premise bundle with its meaning, frame and safety statement, so the
             registry can name one pinned proposition per form.
-/
module

public import Core.Ast.Expression.Index.Satisfiable

@[expose] public section

namespace Gabbro.Core.Ast.Index

def ForInFormAussage : Prop := ForInSatisfiable

def ForEnumerateFormAussage : Prop := ForEnumerateSatisfiable

def IndicesFormAussage : Prop := IndicesSatisfiable

def PositionFormAussage : Prop := PositionSatisfiable

def IndexElseFormAussage : Prop := IndexElseSatisfiable ∧ IndexElseNoHaltAussage

def AccessFormAussage : Prop := AccessSatisfiable ∧ IndexAccessInboundsAussage

def SplitAtFormAussage : Prop := SplitAtSatisfiable

def ChunksFormAussage : Prop :=
  ChunksSatisfiable ∧ (∀ n k positive m, m ∈ chunkLengths n k positive → m ≤ n)

def WindowsFormAussage : Prop :=
  WindowsSatisfiable ∧ (∀ n k (bound : k ≤ n) m, m ∈ windowLengths n k → m ≤ n)

def ZipFormAussage : Prop := ZipSatisfiable

def PrefixFormAussage : Prop := PrefixSatisfiable

def ResizeFormAussage : Prop := ResizeSatisfiable ∧ IdxInvalidAfterResizeAussage

/-- The whole U2 bundle: every form has a nonempty instance and its decided rule is proved. -/
def IndexFormsAussage : Prop :=
  ForInFormAussage ∧ ForEnumerateFormAussage ∧ IndicesFormAussage ∧ PositionFormAussage ∧
  IndexElseFormAussage ∧ AccessFormAussage ∧ SplitAtFormAussage ∧ ChunksFormAussage ∧
  WindowsFormAussage ∧ ZipFormAussage ∧ PrefixFormAussage ∧ ResizeFormAussage

theorem indexFormsAussage : IndexFormsAussage := by
  exact ⟨forIn_satisfiable, forEnumerate_satisfiable, indices_satisfiable, position_satisfiable,
    ⟨indexElse_satisfiable, indexElse_noHalt⟩,
    ⟨access_satisfiable, idx_access_inbounds⟩,
    splitAt_satisfiable,
    ⟨chunks_satisfiable, chunkLengths_bounded⟩,
    ⟨windows_satisfiable, windowLengths_bounded⟩,
    zip_satisfiable, prefix_satisfiable,
    ⟨resize_satisfiable, idx_invalid_after_resize⟩⟩

end Gabbro.Core.Ast.Index
