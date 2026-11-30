module

public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CoreId

open Gabbro.Core.Text

/-- Every identity read prints to exactly its canonical token production. -/
def CoreIdPrintAussage : Prop :=
  ∀ (form : CoreIdForm) (tree : CoreIdTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a destination or handler. -/
def CoreIdElaborateAussage : Prop :=
  ∀ (form : CoreIdForm) (tree : CoreIdTree form) (scope : CoreIdScope)
    (op : CoreIdInstruction),
    elaborateCoreId scope tree = some op → CoreIdElaborationResult tree scope op

/-- The checker decision is sound and complete: a core outside the context's
    range is refused, never reported as an identity. -/
def CoreIdAdmissibleAussage : Prop :=
  (∀ s, coreIdAdmissible s = true → 0 < s.coreCount ∧ s.core < s.coreCount) ∧
  (∀ s, 0 < s.coreCount ∧ s.core < s.coreCount → coreIdAdmissible s = true)

/-- An out-of-range core takes the else channel with an unchanged frame. -/
def CoreIdElseAussage : Prop :=
  ∀ (s : CoreIdState) destination handler, coreIdAdmissible s = false →
    evaluateCoreId s destination handler = some (s, .elseId handler)

/-- Stability for the lifetime of a context: an admitted read binds the acting
    core, keeps the context and the core unchanged, and changes only the named
    destination slot. The bound slot then holds exactly that core. -/
def CoreIdStabilityAussage : Prop :=
  ∀ (s : CoreIdState) destination handler (next : CoreIdState) id,
    evaluateCoreId s destination handler = some (next, .read id) →
      id = s.core ∧ next.core = s.core ∧ next.context = s.context ∧
      next.werte destination = some id ∧ coreIdStable next destination ∧
      (∀ slot, slot ≠ destination → next.werte slot = s.werte slot)

/-- Every value a context reports for the acting core lies in `[0, kernzahl)`.
    This is a proposition about a state and a stable slot; it does not mention
    the evaluator or repeat its defining equality. -/
def CoreIdBoundAussage : Prop :=
  ∀ (s : CoreIdState) destination value,
    coreIdAdmissible s = true → coreIdStable s destination →
    s.werte destination = some value → value < s.coreCount

/-- A non-degenerate instance: in a four-core context the acting core 2 is read
    into slot 0, and the result is stable there. -/
def CoreIdSatisfiableAussage : Prop :=
  ∃ (op : CoreIdInstruction) (s : CoreIdState) (outcome : CoreIdState × CoreIdResult),
    op = .read 0 0 ∧ s.coreCount = 4 ∧ s.core = 2 ∧
    evaluateCoreId s 0 0 = some outcome ∧ outcome.2 = .read 2 ∧
    outcome.1.werte 0 = some 2

/-- The complete proved statement of the single L5.6 form. -/
def CoreIdReadAussage : Prop :=
  CoreIdPrintAussage ∧ CoreIdElaborateAussage ∧ CoreIdSatisfiableAussage

/-- The complete proved packet of the L5.6 family. -/
def CoreIdAussage : Prop :=
  CoreIdReadAussage ∧ CoreIdAdmissibleAussage ∧ CoreIdElseAussage ∧
    CoreIdStabilityAussage ∧ CoreIdBoundAussage

end Gabbro.Core.Ast.LowLevel.CoreId
