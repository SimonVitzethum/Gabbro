module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  No printed body line reads as a declaration line. The well-formedness of a
  printed header/body text is used through `declsWellFormed_printTextOf` and
  `wellFormedText_printTextOf` from `Ref.RefNamed.Common`.
-/

/-- No printed body line reads as a declaration line. -/
theorem declareLine_printStmt {s : Stmt} (hs : StmtTextOk s) :
    declareLine (joinWords (printStmt s)) = false := by
  cases s <;> simp only [declareLine, wordsOf_printStmt hs, printStmt] <;> rfl

end Gabbro.Core.Goal.M1.RefAB
