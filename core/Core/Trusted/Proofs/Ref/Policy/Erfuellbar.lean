module

public import Core.Trusted.Proofs.Ref.Policy.Agreement

@[expose] public section

-- Joint satisfiability of the policy premise bundle: one text in which every policy part
-- occurs, read by the trusted reader, with a part where the two readers agree. This is a
-- lemma over general text and trees, not a run of any compiler.

namespace Gabbro.Core.Policy

open Gabbro.Core.Text
open Gabbro.Core.Ast

/-- A token stream containing each of the eight policy parts exactly once. -/
def sampleTokens : List Token :=
  [ .punctuation ['@'], .word ['s', 'e', 'c', 'r', 'e', 't'], .punctuation ['('], .punctuation [')'],
    .word ['r', 'e', 'l', 'e', 'a', 's', 'e'], .natural 7, .punctuation [','], .word ['x'],
    .punctuation [','],
    .word ['c', 'l', 'a', 'u', 's', 'e'], .word ['e', 'n', 's', 'u', 'r', 'e', 's'], .word ['p'],
    .word ['d', 'o', 'm', 'a', 'i', 'n'], .natural 3,
    .word ['b', 'u', 'd', 'g', 'e', 't'], .word ['t', 'i', 'm', 'e'], .natural 100,
    .word ['p', 'r', 'o', 't', 'e', 'c', 't', 'e', 'd'], .word ['r', 'e', 'g'],
    .word ['l', 'e', 't'], .word ['h'], .punctuation ['='], .word ['l', 'o', 'a', 'd'],
    .word ['m', 'o', 'd', 'u', 'l', 'e'], .word ['b'], .word ['a', 's'], .word ['I'],
    .word ['o', 'n'], .word ['c', 'o', 'r', 'e', 's'], .word ['k'], .word ['e', 'l', 's', 'e'],
    .word ['b', 'a', 'd'], .punctuation [';'],
    .word ['g', 'e', 'n', 'u', 'i', 'n', 'e'], .word ['G'] ]

/-- The premise bundle holds jointly: a text exists in which all eight parts occur, the
    trusted reader finds each of them, and the two readers agree on a label. -/
theorem PolicyParseErfuellbarAussage :
    ∃ tokens : List Token, ∃ data : PolicyData,
      PolicyParse tokens = data ∧
      data.labels.length = 1 ∧ data.releases.length = 1 ∧ data.clauses.length = 1 ∧
      data.domains.length = 1 ∧ data.budgets.length = 1 ∧ data.protectedParts.length = 1 ∧
      data.interfaces.length = 1 ∧ data.genuine.length = 1 ∧
      labelAt tokens = some ⟨true⟩ := by
  refine ⟨sampleTokens, PolicyParse sampleTokens, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

/-- The interface premise is satisfiable: a module-load tree has a production token list. -/
theorem PolicyInterfaceErfuellbarAussage {form : LowLevel.ModuleForm} (tree : LowLevel.ModuleTree form) :
    ∃ tokens : List Token, tree.production tokens := by
  exact ⟨(tree.printPieces.map PrintedToken.value), LowLevel.moduleTree_production_print tree⟩

end Gabbro.Core.Policy
