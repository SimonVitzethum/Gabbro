module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Tier-1 declarations allowed proof terms in cast-machinery positions
    (`Eq.mpr`/`Eq.mp`/`cast`, `GetElem.getElem`, `Fin.mk`, `Classical.choose`/`choice`),
    one entry per measured head constant with the exact number of such proof positions
    the definition carries today (`Dependencies.lean`, `embeddedProofs` and
    `machineryProofHeads`). An exemption for a missing definition, a duplicate entry, or a
    budget the definition does not use up exactly fails the audit, so an added machinery
    proof position in a listed definition is refused until the exemption is re-measured.
    Entries (measured over the tier-1 modules):
    - `Execution.eraseSize` (1 `Classical.choose` position):
      `Classical.choose (Classical.choose_spec hs)` — the existential is the hypothesis
      variable of the definition's own `if`.
    - `endViewSegS` (2 `Classical.choose` positions): `Classical.choose h` /
      `Classical.choose h.2` — the existential is a hypothesis of the definition itself.
    `Code.joinAt` and `sJoinAt` carry no machinery proof position (their `choose`
    argument is the hypothesis variable itself, exempt by shape) and need no entry. -/
public meta def embeddedProofAllowlist : Array (Name × Name × Nat) := #[
  (`Gabbro.Core.Axiomatic.Execution.eraseSize, ``Classical.choose, 1),
  (`Gabbro.Core.S.endViewSegS, ``Classical.choose, 2)]

end Gabbro.Core.Waechter
