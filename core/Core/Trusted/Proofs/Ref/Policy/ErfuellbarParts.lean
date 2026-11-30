module

public import Core.Trusted.Proofs.Ref.Policy.AgreementParts

@[expose] public section

-- Joint satisfiability of each new premise bundle at a real example: a source tree, its canonical
-- token production and the trusted reader finding exactly the part that the tree carries. These
-- are closed examples over small token lists, not runs of a compiler.

namespace Gabbro.Core.Policy

open Gabbro.Core.Text

/-- The clause premise holds: an `ensures p` clause is read by the trusted reader. -/
theorem PolicyClauseErfuellbarAussage :
    ∃ tree : ClauseSource, ∃ tokens : List Token,
      tree.production tokens ∧ clauseAt tokens = some (clauseOf tree) := by
  let tree : ClauseSource := ⟨['e', 'n', 's', 'u', 'r', 'e'], ['p']⟩
  refine ⟨tree, tree.tokens, ?_, ?_⟩
  · exact tree.production_print
  · rfl

/-- The domain premise holds: a numbered isolation domain is read by the trusted reader. -/
theorem PolicyDomainErfuellbarAussage :
    ∃ tree : DomainSource, ∃ tokens : List Token,
      tree.production tokens ∧ domainAt tokens = some (domainOf tree) := by
  let tree : DomainSource := ⟨3⟩
  refine ⟨tree, tree.tokens, ?_, ?_⟩
  · exact tree.production_print
  · rfl

/-- The budget premise holds: a named amount is read by the trusted reader. -/
theorem PolicyBudgetErfuellbarAussage :
    ∃ tree : BudgetSource, ∃ tokens : List Token,
      tree.production tokens ∧ budgetAt tokens = some (budgetOf tree) := by
  let tree : BudgetSource := ⟨['t', 'i', 'm', 'e'], 100⟩
  refine ⟨tree, tree.tokens, ?_, ?_⟩
  · exact tree.production_print
  · rfl

/-- The `protected` premise holds: a named part is read by the trusted reader. -/
theorem PolicyProtectedErfuellbarAussage :
    ∃ tree : ProtectedSource, ∃ tokens : List Token,
      tree.production tokens ∧ protectedAt tokens = some (protectedOf tree) := by
  let tree : ProtectedSource := ⟨['r', 'e', 'g']⟩
  refine ⟨tree, tree.tokens, ?_, ?_⟩
  · exact tree.production_print
  · rfl

/-- The `Genuine` premise holds: a descriptor is read by the trusted reader. -/
theorem PolicyGenuineErfuellbarAussage :
    ∃ tree : GenuineSource, ∃ tokens : List Token,
      tree.production tokens ∧ genuineAt tokens = some (genuineOf tree) := by
  let tree : GenuineSource := ⟨['G']⟩
  refine ⟨tree, tree.tokens, ?_, ?_⟩
  · exact tree.production_print
  · rfl

end Gabbro.Core.Policy
