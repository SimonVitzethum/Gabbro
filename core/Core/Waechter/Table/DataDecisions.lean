module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Closed data decisions outside the small finite fragment that the audit allows
    (`Decision.lean`, `dataDecisionErrors`), one entry per measured goal: the entry names
    the declaration and the structural hash of the exact goal proposition, so a new closed
    decision in a listed declaration is still refused until the exemption is re-measured.
    An entry whose declaration does not exist, or that frees no closed decision in the
    audited declarations, fails the audit. Entries (measured over the tree, with reasons):
    the `declOfWords_<word>` theorems of `Core/Trusted/Proofs/Decl/DeclRoundTrip.lean`
    state the word alternatives of `declOfWords`, and their closed decisions are the word
    matches themselves; `auditEnvironment` is the guard's own import loader;
    `udTrap_erfuellbar` states the encodability of one displacement, which
    `SInstr.encodable` defines as a decision, and proves it by `omega`, not by evaluating
    the decision. A closed data decision in any other declaration, or under any other goal
    of a listed declaration, fails the audit. -/
public meta def dataDecisionAllowlist : Array (Name × UInt64) := #[
  (`Gabbro.Core.Ref.declOfWords_asks, 1864765710),
  (`Gabbro.Core.Ref.declOfWords_asks, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_asks, 1667237493),
  (`Gabbro.Core.Ref.declOfWords_asks, 2244002246),
  (`Gabbro.Core.Ref.declOfWords_device, 2244002246),
  (`Gabbro.Core.Ref.declOfWords_device, 1667237493),
  (`Gabbro.Core.Ref.declOfWords_device, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_faults, 1864765710),
  (`Gabbro.Core.Ref.declOfWords_faults, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_faults, 1667237493),
  (`Gabbro.Core.Ref.declOfWords_faults, 2244002246),
  (`Gabbro.Core.Ref.declOfWords_privacy, 964529022),
  (`Gabbro.Core.Ref.declOfWords_privacy, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_protocol, 1864765710),
  (`Gabbro.Core.Ref.declOfWords_protocol, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_random, 1667237493),
  (`Gabbro.Core.Ref.declOfWords_random, 2244002246),
  (`Gabbro.Core.Ref.declOfWords_sends, 1864765710),
  (`Gabbro.Core.Ref.declOfWords_sends, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_sends, 1667237493),
  (`Gabbro.Core.Ref.declOfWords_sends, 2244002246),
  (`Gabbro.Core.Ref.declOfWords_session, 3714424820),
  (`Gabbro.Core.Ref.declOfWords_session, 424258469),
  (`Gabbro.Core.Ref.declOfWords_session, 4106842556),
  (`Gabbro.Core.Ref.declOfWords_session, 3270818714),
  (`Gabbro.Core.Ref.declOfWords_session, 371326973),
  (`Gabbro.Core.Ref.declOfWords_session, 3073815152),
  (`Gabbro.Core.Waechter.auditEnvironment, 963201857),
  (`Gabbro.Core.S.udTrap_erfuellbar, 3418555784)]

end Gabbro.Core.Waechter
