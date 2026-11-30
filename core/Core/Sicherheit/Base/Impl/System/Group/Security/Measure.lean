module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common

/-
  The `measure` rule. Extending the measurement log is modelled as an acquiring-ordered read that
  records one event. The reference vocabulary has no dedicated measurement step; the closest
  available step is `Ref.Step.access`, and the reported refinement gap is a dedicated measure step
  with a measurement-log field in `Ref.State`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A measurement is a read access. -/
def measureSpec (op : AccessOp) : Prop := op.read = true

def measureRule : GroupRule := fun s e t => ∃ op, measureSpec op ∧ accessRel s op e t

def measureRules (r : GroupRules) : GroupRules := { r with measure := measureRule }

theorem measureToRef : AccessToRefAussage := accessToRef

theorem measureErrorIff : AccessErrorIffAussage := accessErrorIff

theorem measureFrame : AccessFrameAussage := accessFrame

theorem measureCan_erfuellbar : ∃ (s : BaseSystem) (op : AccessOp), measureSpec op ∧ accessCan s op :=
  ⟨accessTestStart, measureOp0, rfl, accessCan_measure⟩

end Gabbro.Core.Base.Impl
