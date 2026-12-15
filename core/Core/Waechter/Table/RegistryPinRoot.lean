module
public meta import Lean
public meta import Core.Trusted.Proofs.Decl.RegistryStmt
public meta import Core.Waechter.Registry

open Lean

namespace Gabbro.Core.Waechter

/-- The collective pin root of the `Stmt` registry: one definition whose value is the tuple of
    every `registryEntry_*` proof, so its pin hash walks the schema and every entry in a single
    closure (PERFECT-MODEL §6.5). `Registry.lean` requires this root to be pinned for every
    configured family, beside the family schema itself. -/
public meta def registryPinRoot :
  RegistryEntry `Gabbro.Core.Ref.Stmt.const (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.const) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.arith (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.arith) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.jump (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.jump) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.branch (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.branch) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.alloc (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.alloc) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.allocS (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.allocS) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.free (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.free) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.load (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.load) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.store (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.store) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.swap (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.swap) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.fence (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.fence) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.send (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.send) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.ask (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.ask) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.take (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.take) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.grant (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.grant) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.pick (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.pick) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.quarantine (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.quarantine) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.revoke (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.revoke) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.erase (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.erase) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.persist (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.persist) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.protect (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.protect) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.spawn (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.spawn) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.join (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.join) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.stop (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.stop) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.switchDomain (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.switchDomain) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.clock (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.clock) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.crypto (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.crypto) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.wrap (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.wrap) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.lock (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.lock) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.unlock (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.unlock) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.ctEq (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.ctEq) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.mark (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.mark) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.require (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.require) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.assert (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.assert) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.msgPayload (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.msgPayload) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.msgPresent (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.msgPresent) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.share (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.share) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.hash (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.hash) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.mac (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.mac) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.flushTiming (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.flushTiming) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.preempt (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.preempt) ×
  RegistryEntry `Gabbro.Core.Ref.Stmt.allocP (Gabbro.Core.Ref.stmtSchema `Gabbro.Core.Ref.Stmt.allocP)
  := (Gabbro.Core.Ref.registryEntry_const, Gabbro.Core.Ref.registryEntry_arith, Gabbro.Core.Ref.registryEntry_jump,
  Gabbro.Core.Ref.registryEntry_branch, Gabbro.Core.Ref.registryEntry_alloc, Gabbro.Core.Ref.registryEntry_allocS,
  Gabbro.Core.Ref.registryEntry_free, Gabbro.Core.Ref.registryEntry_load, Gabbro.Core.Ref.registryEntry_store,
  Gabbro.Core.Ref.registryEntry_swap, Gabbro.Core.Ref.registryEntry_fence, Gabbro.Core.Ref.registryEntry_send,
  Gabbro.Core.Ref.registryEntry_ask, Gabbro.Core.Ref.registryEntry_take, Gabbro.Core.Ref.registryEntry_grant,
  Gabbro.Core.Ref.registryEntry_pick, Gabbro.Core.Ref.registryEntry_quarantine, Gabbro.Core.Ref.registryEntry_revoke,
  Gabbro.Core.Ref.registryEntry_erase, Gabbro.Core.Ref.registryEntry_persist, Gabbro.Core.Ref.registryEntry_protect,
  Gabbro.Core.Ref.registryEntry_spawn, Gabbro.Core.Ref.registryEntry_join, Gabbro.Core.Ref.registryEntry_stop,
  Gabbro.Core.Ref.registryEntry_switchDomain, Gabbro.Core.Ref.registryEntry_clock,
  Gabbro.Core.Ref.registryEntry_crypto, Gabbro.Core.Ref.registryEntry_wrap, Gabbro.Core.Ref.registryEntry_lock,
  Gabbro.Core.Ref.registryEntry_unlock, Gabbro.Core.Ref.registryEntry_ctEq, Gabbro.Core.Ref.registryEntry_mark,
  Gabbro.Core.Ref.registryEntry_require, Gabbro.Core.Ref.registryEntry_assert,
  Gabbro.Core.Ref.registryEntry_msgPayload, Gabbro.Core.Ref.registryEntry_msgPresent,
  Gabbro.Core.Ref.registryEntry_share, Gabbro.Core.Ref.registryEntry_hash, Gabbro.Core.Ref.registryEntry_mac,
  Gabbro.Core.Ref.registryEntry_flushTiming, Gabbro.Core.Ref.registryEntry_preempt,
  Gabbro.Core.Ref.registryEntry_allocP
)

end Gabbro.Core.Waechter
