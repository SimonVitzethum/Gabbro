module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common

/-
  The `nonceCreate` rule. A nonce is a linear cell: one creation binds one handle, and the reference
  step records it with kind `nonce` so later crypto steps can decide single use.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The specification selects nonce cells at the public label. -/
def nonceCreateSpec (o : AllocSpec) : Prop := o.kind = .nonce ∧ o.label = 0

def nonceCreateRule : GroupRule := allocRule nonceCreateSpec

def nonceCreateRules (r : GroupRules) : GroupRules := { r with nonceCreate := nonceCreateRule }

theorem nonceCreateToRef : AllocToRefAussage nonceCreateSpec := allocToRef nonceCreateSpec

theorem nonceCreateErrorIff : AllocErrorIffAussage nonceCreateSpec := allocErrorIff nonceCreateSpec

theorem nonceCreateFrame : AllocFrameAussage := allocFrame

/-- A fresh nonce cell exists next to the key cell of the group run. -/
theorem nonceCreateCan_erfuellbar : ∃ (s : BaseSystem) (o : AllocSpec), nonceCreateSpec o ∧ allocCan s o := by
  refine ⟨allocApply groupStart keyCreateOp0, nonceCreateOp0, ?_, ?_⟩
  · simp only [nonceCreateSpec, nonceCreateOp0, reduceCtorEq, and_self]
  · exact allocCan_next groupStart keyCreateOp0 nonceCreateOp0 (allocFresh_none 200 1)
      (Or.inl (by decide))

end Gabbro.Core.Base.Impl
