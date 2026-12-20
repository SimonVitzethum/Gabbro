module

public import Core.Trusted.Proofs.AB.Agree.Crash
public import Core.Trusted.Proofs.AB.TemporalCrypto
public import Core.Trusted.Proofs.AB.Agree.Labels
public import Core.Trusted.Proofs.AB.Run.TheoremMain

/-
  A and B agree leg by leg: the reading of every run of A that keeps A's guarantees, its declared releases,
  protocols and reach keeps every guarantee the goal states of an execution of B. Each leg is stated over
  A and over B and proved on both sides; this theorem connects the two statements of every leg.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Every leg A keeps holds in B for the reading of the run. -/
theorem agree_all {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (hrel : ReleasesDeclared decl (State.empty dom dR) run) (hprot : Gabbro.Core.Axiomatic.ProtocolsKept decl.protocol run)
    (hreach : ReachKept decl (State.empty dom dR) run) :
    Consistent (readX dom dR run) decl.constDuration decl.budget decl.recover decl.outside ∧ MemoryWithin (readX dom dR run) decl.memLimit ∧
      StoresWithinLabel (readX dom dR run) ∧ ClausesKept (readX dom dR run) ∧
      Gabbro.Core.Axiomatic.OutsideCleared (readX dom dR run) hw decl.outside decl.clearance ∧
      SharesConfined (readX dom dR run) ∧ HoldWithin (readX dom dR run) decl.holdLimit ∧
      (readX dom dR run).ReleasesDeclared decl.release ∧ Typed (readX dom dR run) ∧
      (readX dom dR run).ProtocolsKept decl.protocol ∧ (readX dom dR run).ReachKept decl.reach decl.outside ∧
      AskOnce (readX dom dR run) ∧ SpawnsConfined (readX dom dR run) decl.device ∧ LockRanked (readX dom dR run) ∧
      ErasesOrdered (readX dom dR run) :=
  ⟨{ wellFormed := hR.wf
     spatial := agree_spatial hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
     temporal := agree_temporal hR
     disjoint := reading_disjoint dom hR.guar.memorySafe
     raceFree := agree_raceFree hR
     current := agree_current hR
     noLeak := agree_noLeak hR
     confined := agree_confined hR
     lockDiscipline := agree_lockDiscipline hR
     askProvenance := agree_askProvenance hR
     constTime := agree_constTime hR.guar.constTime
     noDownFlow := agree_noDownFlow hR.guar.noDownFlow
     cryptoHygiene := agree_cryptoHygiene hR
     erasure := agree_erasure hR
     budgetsMet := agree_budgetsMet hR
     required := agree_required hR hR.guar.required.2
     crashConsistent := agree_crashConsistent hR
<<<<<<< HEAD
     lockExclusive := reading_lockExclusive hR.guar.lockDiscipline (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) dom
     readsFrom := reading_readsFrom hR.origin hR.guar.memorySafe hR.hb
        (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
        (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) },
    agree_memoryWithin hR, agree_storesWithinLabel hR.guar.memorySafe hR.guar.noDownFlow
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic),
    agree_clauses hR.guar.clausesHold, agree_outsideCleared hR.guar.confinement hR.guar.outsideCleared
      (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic),
    agree_sharesConfined hR, agree_holdWithin hR, agree_releases hrel, agree_typed hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic),
    agree_protocolsKept hR hprot, agree_reach hreach, agree_askOnce hR.guar.askProvenance (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic),
    agree_spawnsConfined hR.guar.confinement hR.guar.outsideCleared (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic), agree_lockRanked hR, agree_erasesOrdered hR⟩
=======
     lockExclusive := reading_lockExclusive hR.guar.lockDiscipline dom
     readsFrom := reading_readsFrom hR.origin hR.guar.memorySafe hR.hb },
    agree_memoryWithin hR, agree_storesWithinLabel hR.guar.memorySafe hR.guar.noDownFlow,
    agree_clauses hR.guar.clausesHold, agree_outsideCleared hR.guar.confinement hR.guar.outsideCleared,
    agree_sharesConfined hR, agree_holdWithin hR, agree_releases hrel, agree_typed hR,
    agree_protocolsKept hR hprot, agree_reach hreach, agree_askOnce hR.guar.askProvenance,
    agree_spawnsConfined hR.guar.confinement hR.guar.outsideCleared, agree_lockRanked hR, agree_erasesOrdered hR⟩
>>>>>>> 8dec99d5775850f5a825f23b7da6f79d15f25466

/-- Every run of A with its guarantees is, read as events, an execution of B. -/
theorem aRunsAreBExecutions : ARunsAreBExecutionsAussage := by
  intro code decl hw dom dR es u hreach hg
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) := ⟨(reaches_origin hreach (fun _ h => absurd h List.not_mem_nil) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2, hg⟩
  exact readX_executionOf hreach hg (agree_confined hR) (agree_sharesConfined hR)

end Gabbro.Core.AB
