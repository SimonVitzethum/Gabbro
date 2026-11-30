module

public import Core.Sicherheit.Base.Impl.Measures

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Every range frame descends its counter by one. The step from a frame at the head keeps the
    endpoint, advances the current index and leaves the advanced frame in the continuation; the
    remaining count therefore drops strictly. -/
def ForLoopFrameDescendsAussage (scope : Scope) : Prop :=
  ∀ (functions : List BFunction), ForRangeCounterVC (scope := scope) functions

theorem forLoop_frame_descends (scope : Scope) : ForLoopFrameDescendsAussage scope := by
  intro functions result binding body rlo rhi start stop current
    typeEq startLower stopUpper fromStart env outerRest inside
  cases body with
  | braces block =>
      have lower : rlo ≤ current := by omega
      have upper : current ≤ rhi := by omega
      let index : Wert binding.type := by
        rw [typeEq]
        exact ⟨current, lower, upper⟩
      let nextFrame : BFrame scope scope :=
        .forLoop binding rlo rhi start stop (current + 1) typeEq startLower stopUpper (by omega) (.braces block)
      let bracedFrame : BFrame scope (binding :: scope) := BFrame.braced [binding] (by rfl)
      refine ⟨mk (Umgebung.erweitere env binding index)
        (BCont.cons (BFrame.block block)
          (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
            (BCont.cons bracedFrame (BCont.cons nextFrame outerRest)))) .running functions, ?_, ?_, ?_⟩
      · unfold BaseStep baseStep stepFrameTotal
        simp only [stepFrame, inside, ↓reduceDIte, enterForIteration, enterBraced, nextFrame,
          bracedFrame, index, Option.getD_some]
        rfl
      · simp only [HasForLoopFrame, nextFrame]
        exact Or.inl ⟨rfl, rfl⟩
      · simp only [forLoopRemaining]
        omega

/-- The counter variant discharges the forRange verification condition of a loop occurrence. -/
theorem forRangeLoopVC (functions : List BFunction) (invs : (l : LoopSite) → LoopInv l)
    {scope : Scope} {result : Option (Ty .value)} {low lowHi highLo high : Int}
    (name : Identifier) (ordinary : ordinaryLocal name)
    (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high))
    (staticLo : lo.static) (staticHi : hi.static)
    (body : BBraced result (rangeBinding name (min low high) (max high low) :: scope))
    (enclosing : List (EnclosingLoop scope)) :
    LoopVC functions invs ⟨.forRange name ordinary lo hi staticLo staticHi body, enclosing⟩ := by
  intro env _hencl _hinv
  exact forLoop_frame_descends scope functions

end Gabbro.Core.Base.Impl

end
