module

public import Core.Trusted.Proofs.K3.M1.StmtOk

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Printed forms for the cryptographic segment of `p_big` (assignment K3-W3): the `wrap`
  form and the nonce-carrying `crypto` form with no outside-chosen algorithm, with numeral
  operands. Since K3-WR the wrap destination and the crypto nonce are handle registers, so
  both operands print as ordinary numeral register words.
-/

/-- The form `.wrap (.num k) (.num d)` fits a printed line. -/
theorem stmtTextOk_wrap {k d : Nat} : StmtTextOk (.wrap (.num k) (.num d)) := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro w hw
  simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact wordOk_wrap_word
  · exact wordOk_numWord k
  · exact wordOk_numWord d

/-- The form `.crypto (.num k) (some (.num n)) pu none` fits a printed line: the nonce is
    the numeral handle register `n` and no algorithm register is cited. -/
theorem stmtTextOk_crypto_nonce {k n pu : Nat} :
    StmtTextOk (.crypto (.num k) (some (.num n)) pu none) := by
  refine ⟨⟨trivial, optPrintable_num n, trivial⟩, ?_⟩
  intro w hw
  simp only [printStmt, printOperand, printOptOperand, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact wordOk_crypto_word
  · exact wordOk_numWord k
  · exact wordOk_numWord n
  · exact wordOk_numWord pu
  · exact wordOk_none_word

end Gabbro.Core.Goal.M1
