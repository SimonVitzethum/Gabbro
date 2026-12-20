module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Proposition-valued definitions outside the base machines that relate two values of one type of
    `Core` and are no step or run of a machine (`Check.lean`, `stateMachineErrors`), each measured over
    the tree with its reason: `Canonicalisation` (both names) relates a written text to its canonical
    form, a lexical equivalence of texts; `FaultKindWithin` relates a declared fault kind to an actual
    one, a bound of a catalogue row; `HammerReachAussage` and `RowsSeparatedAussage` relate two memory
    frames of one hammering row, a geometric reach of the hardware; `SameTokens` relates two raw texts with
    the same semantic tokens, a lexical equivalence of texts (staged text step). None of them is a state, a step or
    a run. Every entry must name an existing definition; any other such relation fails the audit. -/
public meta def valueRelationAllowlist : Array Name := #[
  `Gabbro.Core.Text.Canonicalisation,
  `Gabbro.Core.Text.Syntax.Canonicalisation,
  `Gabbro.Core.Katalog.Rows.FaultKindWithin,
  `Gabbro.Core.Katalog.Rows.HammerReachAussage,
  `Gabbro.Core.Katalog.Rows.RowsSeparatedAussage,
  `Gabbro.Core.Ref.SameTokens]

end Gabbro.Core.Waechter
