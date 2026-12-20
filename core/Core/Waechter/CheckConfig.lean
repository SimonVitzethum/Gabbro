module
public meta import Lean
meta import Lean.Elab.Task
public meta import Core.Waechter.AussagePins
public meta import Core.Waechter.AussagenErweitert
public meta import Core.Waechter.Binder
public meta import Core.Waechter.Closing
public meta import Core.Waechter.Decision
public meta import Core.Waechter.Pins
public meta import Core.Waechter.PinTable
public meta import Core.Waechter.Registry
public meta import Core.Waechter.Safety
public meta import Core.Waechter.Semantics
public meta import Core.Waechter.Source
public meta import Core.Waechter.StrukturPropErlaubt
public meta import Core.Waechter.Table.DataDecisions
public meta import Core.Waechter.Table.EmbeddedProofs
public meta import Core.Waechter.Table.ValueRelations

open Lean Elab Command

namespace Gabbro.Core.Waechter

/- The `Stmt` family is registered with skeleton entries (parse, elaboration, occurrence,
   acceptance and satisfiability from the proved round trips; the middle fields read as the
   corresponding statements about the `Instr` elaboration until the base calculus exists).
   Pinned packets and `closing` enter with the base translations (M6) and the M12 frame. -/

public meta def registry : Array RegistryFamily :=
  #[⟨`Gabbro.Core.Ref.Stmt, `Gabbro.Core.Ref.stmtSchema,
    #[
    (`Gabbro.Core.Ref.Stmt.const, `Gabbro.Core.Ref.registryEntry_const),
    (`Gabbro.Core.Ref.Stmt.arith, `Gabbro.Core.Ref.registryEntry_arith),
    (`Gabbro.Core.Ref.Stmt.jump, `Gabbro.Core.Ref.registryEntry_jump),
    (`Gabbro.Core.Ref.Stmt.branch, `Gabbro.Core.Ref.registryEntry_branch),
    (`Gabbro.Core.Ref.Stmt.alloc, `Gabbro.Core.Ref.registryEntry_alloc),
    (`Gabbro.Core.Ref.Stmt.allocS, `Gabbro.Core.Ref.registryEntry_allocS),
    (`Gabbro.Core.Ref.Stmt.free, `Gabbro.Core.Ref.registryEntry_free),
    (`Gabbro.Core.Ref.Stmt.load, `Gabbro.Core.Ref.registryEntry_load),
    (`Gabbro.Core.Ref.Stmt.store, `Gabbro.Core.Ref.registryEntry_store),
    (`Gabbro.Core.Ref.Stmt.swap, `Gabbro.Core.Ref.registryEntry_swap),
    (`Gabbro.Core.Ref.Stmt.fence, `Gabbro.Core.Ref.registryEntry_fence),
    (`Gabbro.Core.Ref.Stmt.send, `Gabbro.Core.Ref.registryEntry_send),
    (`Gabbro.Core.Ref.Stmt.ask, `Gabbro.Core.Ref.registryEntry_ask),
    (`Gabbro.Core.Ref.Stmt.take, `Gabbro.Core.Ref.registryEntry_take),
    (`Gabbro.Core.Ref.Stmt.grant, `Gabbro.Core.Ref.registryEntry_grant),
    (`Gabbro.Core.Ref.Stmt.pick, `Gabbro.Core.Ref.registryEntry_pick),
    (`Gabbro.Core.Ref.Stmt.quarantine, `Gabbro.Core.Ref.registryEntry_quarantine),
    (`Gabbro.Core.Ref.Stmt.revoke, `Gabbro.Core.Ref.registryEntry_revoke),
    (`Gabbro.Core.Ref.Stmt.erase, `Gabbro.Core.Ref.registryEntry_erase),
    (`Gabbro.Core.Ref.Stmt.persist, `Gabbro.Core.Ref.registryEntry_persist),
    (`Gabbro.Core.Ref.Stmt.protect, `Gabbro.Core.Ref.registryEntry_protect),
    (`Gabbro.Core.Ref.Stmt.spawn, `Gabbro.Core.Ref.registryEntry_spawn),
    (`Gabbro.Core.Ref.Stmt.join, `Gabbro.Core.Ref.registryEntry_join),
    (`Gabbro.Core.Ref.Stmt.stop, `Gabbro.Core.Ref.registryEntry_stop),
    (`Gabbro.Core.Ref.Stmt.switchDomain, `Gabbro.Core.Ref.registryEntry_switchDomain),
    (`Gabbro.Core.Ref.Stmt.clock, `Gabbro.Core.Ref.registryEntry_clock),
    (`Gabbro.Core.Ref.Stmt.crypto, `Gabbro.Core.Ref.registryEntry_crypto),
    (`Gabbro.Core.Ref.Stmt.wrap, `Gabbro.Core.Ref.registryEntry_wrap),
    (`Gabbro.Core.Ref.Stmt.lock, `Gabbro.Core.Ref.registryEntry_lock),
    (`Gabbro.Core.Ref.Stmt.unlock, `Gabbro.Core.Ref.registryEntry_unlock),
    (`Gabbro.Core.Ref.Stmt.ctEq, `Gabbro.Core.Ref.registryEntry_ctEq),
    (`Gabbro.Core.Ref.Stmt.mark, `Gabbro.Core.Ref.registryEntry_mark),
    (`Gabbro.Core.Ref.Stmt.require, `Gabbro.Core.Ref.registryEntry_require),
    (`Gabbro.Core.Ref.Stmt.assert, `Gabbro.Core.Ref.registryEntry_assert),
    (`Gabbro.Core.Ref.Stmt.msgPayload, `Gabbro.Core.Ref.registryEntry_msgPayload),
    (`Gabbro.Core.Ref.Stmt.msgPresent, `Gabbro.Core.Ref.registryEntry_msgPresent),
    (`Gabbro.Core.Ref.Stmt.share, `Gabbro.Core.Ref.registryEntry_share),
    (`Gabbro.Core.Ref.Stmt.hash, `Gabbro.Core.Ref.registryEntry_hash),
    (`Gabbro.Core.Ref.Stmt.mac, `Gabbro.Core.Ref.registryEntry_mac),
    (`Gabbro.Core.Ref.Stmt.flushTiming, `Gabbro.Core.Ref.registryEntry_flushTiming),
    (`Gabbro.Core.Ref.Stmt.preempt, `Gabbro.Core.Ref.registryEntry_preempt),
    (`Gabbro.Core.Ref.Stmt.allocP, `Gabbro.Core.Ref.registryEntry_allocP)], #[]⟩]

public meta def constructorSchemas : Array (Name × Name) := #[]

public meta def scopedEntries : Array RegistryPacket := #[]

public meta def auxiliaryEntries : Array RegistryPacket := #[]

public meta def openAuxiliaryEntries : Array (Name × Name) := #[]

public meta def flowEntries : Array RegistryPacket := #[]

/-- The collective pin root of the guard configuration: one definition whose value bundles the
    configuration lists themselves (the tier-1 module list and its outside-goal reasons, the
    goal module, the registry configuration above, the three allow-lists, the structure
    allow-list and the required pin roots, the tier-3 hardware list, and the size rules of both
    tiers: the weighted-line limits, the line width, the pure-module alias, and the declaration-command words with the
    modules exempted from their scan), so a one-line edit to any of them moves this pin's
    hash instead of silently disabling the rule that reads the list. The pin table and the
    companion table are not bundled: a table cannot pin itself, and the companion entries are
    hashed against the companions' types directly. It stands here because this module already
    holds the registry configuration and is imported by the root outside the pin cycle. -/
public meta def waechterConfigPinRoot :=
  (trustedBaseModules, trustedHardwareModules, trustedOutsideGoal, goalModule, registry,
    constructorSchemas, scopedEntries, auxiliaryEntries, openAuxiliaryEntries, flowEntries,
    valueRelationAllowlist, dataDecisionAllowlist, embeddedProofAllowlist,
    strukturPropErlaubt, requiredPinRoots, trustedBaseLimit, trustedHardwareLimit, tier1LineWidth,
    trustedPureModules, declarationCommands, declarationCommandModules)

end Gabbro.Core.Waechter
