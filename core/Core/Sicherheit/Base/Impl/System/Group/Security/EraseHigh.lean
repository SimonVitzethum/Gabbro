module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common

/-
  The `eraseHigh` rule. At the end of a high value's lifetime its storage is overwritten as part of
  the same step: the register and stack slots are not present in `Shared` or in `Ref.State`, so only
  the memory overwrite is visible here as an ordinary write of zero. The reported refinement gap is
  a dedicated erasure step that covers registers, stack slots and memory together.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Erasure is a write of zero through a live handle. -/
def eraseHighSpec (op : AccessOp) : Prop := op.read = false ∧ op.value = 0

def eraseHighRule : GroupRule := fun s e t => ∃ op, eraseHighSpec op ∧ accessRel s op e t

def eraseHighRules (r : GroupRules) : GroupRules := { r with eraseHigh := eraseHighRule }

theorem eraseHighToRef : AccessToRefAussage := accessToRef

theorem eraseHighErrorIff : AccessErrorIffAussage := accessErrorIff

theorem eraseHighFrame : AccessFrameAussage := accessFrame

theorem eraseHighCan_erfuellbar : ∃ (s : BaseSystem) (op : AccessOp), eraseHighSpec op ∧ accessCan s op :=
  ⟨accessTestStart, eraseOp0, ⟨rfl, rfl⟩, accessCan_erase⟩

end Gabbro.Core.Base.Impl
