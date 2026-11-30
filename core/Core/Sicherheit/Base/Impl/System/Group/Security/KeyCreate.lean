module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common

/-
  The `keyCreate` rule. A key cell is created at a fresh location and its checked handle is bound in
  the creating context. The reference step is `Ref.Step.alloc` with kind `key` and the written purpose.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The specification selects key cells at the public key label. -/
def keyCreateSpec (o : AllocSpec) : Prop := o.kind = .key ∧ o.label = 1

def keyCreateRule : GroupRule := allocRule keyCreateSpec

def keyCreateRules (r : GroupRules) : GroupRules := { r with keyCreate := keyCreateRule }

theorem keyCreateToRef : AllocToRefAussage keyCreateSpec := allocToRef keyCreateSpec

theorem keyCreateErrorIff : AllocErrorIffAussage keyCreateSpec := allocErrorIff keyCreateSpec

theorem keyCreateFrame : AllocFrameAussage := allocFrame

/-- A fresh key cell exists together with the premises of the group theorems. -/
theorem keyCreateCan_erfuellbar : ∃ (s : BaseSystem) (o : AllocSpec), keyCreateSpec o ∧ allocCan s o := by
  refine ⟨groupStart, keyCreateOp0, ?_, ?_⟩
  · simp only [keyCreateSpec, keyCreateOp0, reduceCtorEq, and_self]
  · exact allocFresh_none 100 1

end Gabbro.Core.Base.Impl
