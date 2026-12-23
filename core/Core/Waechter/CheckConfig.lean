module
public meta import Lean
meta import Lean.Elab.Task
public meta import Core.Waechter.AussagePins
public meta import Core.Waechter.AussagenErweitert
public meta import Core.Waechter.Binder
public meta import Core.Waechter.Decision
public meta import Core.Waechter.Pins
public meta import Core.Waechter.PinTable
public meta import Core.Waechter.Safety
public meta import Core.Waechter.Source
public meta import Core.Waechter.StrukturPropErlaubt
public meta import Core.Waechter.Table.DataDecisions
public meta import Core.Waechter.Table.EmbeddedProofs
public meta import Core.Waechter.Table.ValueRelations

open Lean Elab Command

namespace Gabbro.Core.Waechter

/-- The collective pin root of the guard configuration: one definition whose value bundles the
    configuration lists themselves (the tier-1 module list, the
    goal module, the three allow-lists, the structure
    allow-list and the required pin roots, the tier-3 hardware list, and the size rules of both
    tiers: the weighted-line limits, the line width, the pure-module alias, and the declaration-command words with the
    modules exempted from their scan), so a one-line edit to any of them moves this pin's
    hash instead of silently disabling the rule that reads the list. The pin table and the
    companion table are not bundled: a table cannot pin itself, and the companion entries are
    hashed against the companions' types directly. It stands here because this module is
    imported by the root outside the pin cycle. -/
public meta def waechterConfigPinRoot :=
  (trustedBaseModules, trustedHardwareModules, goalModule,
    valueRelationAllowlist, dataDecisionAllowlist, embeddedProofAllowlist,
    strukturPropErlaubt, requiredPinRoots, trustedBaseLimit, trustedHardwareLimit, tier1LineWidth,
    trustedPureModules, declarationCommands, declarationCommandModules)

end Gabbro.Core.Waechter
