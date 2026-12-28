module

public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Runtime.Fifo
public import Core.Trusted.Proofs.AB.Runtime.Waits
public import Core.Trusted.Proofs.AB.Runtime.HoldsBase
public import Core.Trusted.Proofs.AB.Runtime.McaBase
public import Core.Trusted.Proofs.AB.Runtime.Seen.LeavesIn
public import Core.Trusted.Proofs.AB.Runtime.Seen.SeenB2

/-
  The runtime of B holds for the reading of a code run that keeps A's guarantees, crashes included: second
  part of the proof that A's runs are B's executions.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The reading of a code run that keeps A's guarantees satisfies every runtime axiom of B. -/
theorem reading_runtime {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw))
    (hg : RunKeeps decl (State.empty dom dR) run hw) (hcoh : hw.dmaCoherent = true) :
    Runtime (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) :=
  ⟨reading_disjoint dom hg.memorySafe (not_mem_restore_of_keys hg.cryptoHygienic),
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne ha hb =>
      reading_freshGenG (dR := dR) (State.empty dom dR) run dom (not_mem_restore_of_keys hg.cryptoHygienic)
        a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ (fun _ => 0) (fun _ => 0) hne (Or.inl ha) (Or.inl hb),
    reading_readsFrom horig hg.memorySafe (hg.faithful hcoh) (reading_hb_forward horig hg hcoh)
      (not_mem_restore_of_keys hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe)
      hcoh,
    reading_coherent hg.memorySafe (hg.faithful hcoh) (reading_hb_forward horig hg hcoh)
      (reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_keys hg.cryptoHygienic))
      (not_mem_restore_of_keys hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_lockExclusive hg.lockTurns (not_mem_restore_of_keys hg.cryptoHygienic) dom,
    reading_fresh hg.memorySafe (hg.faithful hcoh) (reading_hb_forward horig hg hcoh)
      (reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_keys hg.cryptoHygienic)) (not_mem_restore_of_keys hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    fun k i hk hi hne => by
      rcases hk with hk | hk
      · exact reading_crashTotal (readRun (State.empty dom dR) [] run) dom k i hk hi hne
      · rcases Nat.lt_or_gt_of_ne hne with hik | hik
        · exact Or.inl (hb_to_crashWarm hik (by exact isSome_of_lt hi) hk)
        · exact Or.inr (hb_from_crashWarm hik hk (by exact isSome_of_lt hi)),
    reading_waitsOrdered dom run,
    reading_lockFifo horig hg.lockTurns (not_mem_restore_of_keys hg.cryptoHygienic)
      (reading_hb_forward horig hg hcoh),
    reading_scOrder (reading_hb_forward horig hg hcoh), reading_rmwAtomic,
    reading_joinEnded horig (not_mem_restore_of_keys hg.cryptoHygienic),
    reading_waitBeforeAcquire horig (not_mem_restore_of_keys hg.cryptoHygienic)
      (reading_hb_forward horig hg hcoh),
    reading_waitOnce horig (not_mem_restore_of_keys hg.cryptoHygienic)
      (reading_hb_forward horig hg hcoh),
    reading_partsInLine hg.memorySafe (hg.faithful hcoh) (reading_hb_forward horig hg hcoh)
      (reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_keys hg.cryptoHygienic))
      (not_mem_restore_of_keys hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe),
    reading_leavesOne hg.memorySafe (hg.faithful hcoh) (reading_hb_forward horig hg hcoh)
      (reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_keys hg.cryptoHygienic))
      (not_mem_restore_of_keys hg.cryptoHygienic) (not_mem_undWrite_of_memorySafe hg.memorySafe)⟩

end Gabbro.Core.AB
