module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Tier-1 declarations allowed a proof term in a cast-machinery position
    (`Eq.mpr`/`Eq.mp`/`cast`, `GetElem.getElem`, `Fin.mk`, `Classical.choose`/`choice`):
    every such position in tier 1 is listed here with its reason, instead of being
    exempt by head constant alone (`Dependencies.lean`, `embeddedProofs`). A tier-1
    definition not listed here fails the audit when a proof term sits in one of those
    positions; a listed name that no longer contains such a position is harmless but
    visible. Entries (measured over the tier-1 modules):
    - `Execution.eraseSize`: `Classical.choose (Classical.choose_spec hs)` — the
      existential is the hypothesis variable of the definition's own `if`.
    - `Code.joinAt`, `sJoinAt`, `endViewSegS`: `Classical.choose h` / `Classical.choose h.2`
      — the existential is a hypothesis of the definition itself. -/
public meta def embeddedProofAllowlist : Array Name := #[
  `Gabbro.Core.Axiomatic.Execution.eraseSize,
  `Gabbro.Core.Ref.Code.joinAt,
  `Gabbro.Core.S.sJoinAt,
  `Gabbro.Core.S.endViewSegS]

end Gabbro.Core.Waechter
