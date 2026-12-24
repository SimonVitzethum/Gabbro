module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2B
public import Core.Trusted.Proofs.Memory.Order.Forward


/- The device, drain and flush witness runs occur consistently, and every event occurs,
   split out of `OccursEvery` for size. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref


/-- The one-event run of a warm restart. -/
def xCrashW : Execution := Execution.ofList [.crashWarm] (fun _ => 0)

/-- The only event of the warm-restart run is at index `0`. -/
theorem xCrashW_cases : ∀ i (e : Ev), xCrashW.event i = some e → i = 0 ∧ e = .crashWarm := by
  intro i e h
  have h' : ([.crashWarm] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xCrashW_noSw : ∀ i j, ¬ Sw xCrashW i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hn, hj⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _,
        _⟩ | hth
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨⟨_, hi0⟩, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, ⟨_, hj0⟩⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      try rcases hi with hi | hi
    all_goals
      try rcases xCrashW_cases _ _ hi0 with ⟨rfl, heq⟩
    all_goals
      try rcases xCrashW_cases _ _ hj0 with ⟨rfl, heq⟩
    all_goals
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

  · rcases xCrashW_cases _ _ hj with ⟨rfl, heq⟩ <;> cases heq <;>
      rcases xCrashW_cases _ _ hn.1 with ⟨rfl, heq⟩ <;> cases heq
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · refine noThrough (fun k e hk => ?_) _ _ hth
    rcases xCrashW_cases k e hk with ⟨_, rfl⟩ <;> rfl
/-- The crashWarm run is well formed. -/
theorem xCrashW_wf : xCrashW.WellFormed := ofList_wellFormed _ _ xCrashW_noSw

/-- Spatial safety of the crashWarm run: it has no access and no comparison. -/
theorem xCrashW_spatial : Spatial xCrashW := by
  refine ⟨⟨?_, ?_⟩, fun i _ _ _ _ _ _ _ hi => by
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega⟩
  · intro i h e a d hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Temporality of the crashWarm run: the crashWarm event uses no handle, ends no cell and
    creates none. -/
theorem xCrashW_temporal : Temporal xCrashW := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases xCrashW_cases i ev hev with ⟨_, rfl⟩
    cases huses
  · intro i c key dest hev
    rcases xCrashW_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xCrashW_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xCrashW_cases _ _ heq with ⟨_, h2⟩ <;> cases h2
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xCrashW_cases _ _ heq with ⟨_, heq⟩ <;> cases heq
  · intro i l w hh ee hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i l hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq

/-- Disjointness of the crashWarm run: it creates no cell. -/
theorem xCrashW_disjoint : Disjoint xCrashW := by
  have hsize : ∀ a b s g o l k p, xCrashW.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xCrashW_cases _ _ heq with ⟨_, heq⟩ <;> cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
    rcases xCrashW_cases _ _ heq with ⟨_, heq⟩ <;> cases heq

/-- Race freedom of the crashWarm run: it has no access. -/
theorem xCrashW_raceFree : RaceFree xCrashW := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h e a d l w hh ee hi _ _ _ _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j l w hh ee h e a d _ hj _ _ _
    rcases xCrashW_cases _ _ hj with ⟨_, heq⟩; cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Currency of the crashWarm run: it has no access, send or grant. -/
theorem xCrashW_current : Current xCrashW := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c m ch r a hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h a shp hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- The crashWarm run leaks nothing: it ends no context. -/
theorem xCrashW_noLeak : NoLeak xCrashW := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h shp hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c₀ c hsx l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Confinement of the crashWarm run: it grants nothing. -/
theorem xCrashW_confined : Confined xCrashW := by
  intro i c d h a shp hi
  rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Lock discipline of the crashWarm run: it acquires and releases no lock. -/
theorem xCrashW_lockDiscipline : LockDiscipline xCrashW := by
  constructor
  · intro i c l rank hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Answer provenance of the crashWarm run: the crashWarm event cites no answer. -/
theorem xCrashW_askProvenance : AskProvenance xCrashW := by
  intro i e a c m hi hc _
  rcases xCrashW_cases i e hi with ⟨_, rfl⟩
  cases hc

/-- Constant time of the crashWarm run: it compares nothing. -/
theorem xCrashW_constTime : ConstTime xCrashW (some 0) := by
  intro i c a b dur fa fb told n hi _
  rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- No downward flow in the crashWarm run: it sends nothing. -/
theorem xCrashW_noDownFlow : NoDownFlow xCrashW (fun ch => ch) := by
  intro i c m ch r a hi
  rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Cryptographic hygiene of the crashWarm run: it accesses, encrypts, wraps and compares
    nothing. -/
theorem xCrashW_cryptoHygiene : CryptoHygiene xCrashW := by
  have hnw : ∀ i c key dest, xCrashW.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap hnw ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key nonce purpose algo d nf hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key dest hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c a b dur fa fb told hct
    rcases xCrashW_cases i _ hct with ⟨_, heq⟩; cases heq
  · intro i hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

  · intro i hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Erasure of the crashWarm run: it switches no domain and ends no cell. -/
theorem xCrashW_erasure : Erasure xCrashW (fun _ => false) := by
  refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases xCrashW_cases _ _ hi with ⟨_, heq⟩ <;> cases heq
  · rcases xCrashW_cases _ _ hi with ⟨_, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
      rcases xCrashW_cases _ _ he with ⟨_, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
      rcases xCrashW_cases _ _ he with ⟨_, heq⟩ <;> cases heq

/-- Budgets of the crashWarm run: its only event takes no time. -/
theorem xCrashW_budgetsMet : BudgetsMet xCrashW (fun _ => some 0) := by
  intro d b hb is hnodup _ hall
  have hzero : (is.filterMap fun i => (xCrashW.event i).map Ev.archDuration).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    rcases (Option.map_eq_some_iff.mp hxi) with ⟨e, hev, rfl⟩
    rcases xCrashW_cases i e hev with ⟨_, rfl⟩
    rfl
  rw [hzero]
  exact Nat.zero_le b

/-- The crashWarm run is consistent. -/
theorem xCrashW_consistent : Consistent xCrashW (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) true :=
  ⟨xCrashW_wf, xCrashW_spatial, xCrashW_temporal, xCrashW_disjoint, xCrashW_raceFree, xCrashW_current, xCrashW_noLeak,
    xCrashW_confined, xCrashW_lockDiscipline, xCrashW_askProvenance, xCrashW_constTime, xCrashW_noDownFlow,
    xCrashW_cryptoHygiene, xCrashW_erasure, xCrashW_budgetsMet, required_ofList _ _ rfl, (fun k _ img _ => rfl),
    exclusive_ofList _ _ rfl, readsFromReal_ofList _ _ rfl⟩


/-- Every kind of event except `restore` occurs in a consistent run (see `EveryEventOccurs`). -/
theorem everyEventOccurs : EveryEventOccurs := by
  intro e hre hflip hfork
  cases e with
  | alloc _ _ _ _ _ _ _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 1, _, occursAtAlloc, rfl⟩
  | allocFail _ _ _ _ _ _ _ _ _ _ => exact ⟨xAF, 0, (fun _ => some 0), (fun _ => true), (fun _ => false), xAF_consistent, 0, _, occursAtAllocFail, rfl⟩
  | free _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 20, _, occursAtFree, rfl⟩
  | access _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 11, _, occursAtAccess, rfl⟩
  | send _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 23, _, occursAtSend, rfl⟩
  | recv _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 26, _, occursAtRecv, rfl⟩
  | grant _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 14, _, occursAtGrant, rfl⟩
  | quarantine _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 19, _, occursAtQuarantine, rfl⟩
  | endCtx _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 27, _, occursAtEndCtx, rfl⟩
  | fault _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 41, _, occursAtFault, rfl⟩
  | lockWait _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 30, _, occursAtLockWait, rfl⟩
  | touch _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 50, _, occursAtTouch, rfl⟩
  | spec _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 51, _, occursAtSpec, rfl⟩
  | noise _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 52, _, occursAtNoise, rfl⟩
  | writeBack _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 53, _, occursAtWriteBack, rfl⟩
  | spawnFail _ _ _ =>
    exact ⟨xAF, 0, (fun _ => some 0), (fun _ => true), (fun _ => false), xAF_consistent, 1, _, occursAtSpawnFail, rfl⟩
  | spawn _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 25, _, occursAtSpawn, rfl⟩
  | join _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 28, _, occursAtJoin, rfl⟩
  | switchDomain _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 49, _, occursAtSwitchDomain, rfl⟩
  | clockRead _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 31, _, occursAtClockRead, rfl⟩
  | crypto _ _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 16, _, occursAtCrypto, rfl⟩
  | wrap _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 15, _, occursAtWrap, rfl⟩
  | lockAcquire _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 32, _, occursAtLockAcquire, rfl⟩
  | lockRelease _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 33, _, occursAtLockRelease, rfl⟩
  | ask _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 24, _, occursAtAsk, rfl⟩
  | ctEq _ _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 34, _, occursAtCtEq, rfl⟩
  | crash => exact ⟨occursX, 0, _, _, _, occursConsistent, 0, _, occursAtCrash, rfl⟩
  | persist _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 12, _, occursAtPersist, rfl⟩
  | mark _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 39, _, occursAtMark, rfl⟩
  | require _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 40, _, occursAtRequire, rfl⟩
  | protect _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 18, _, occursAtProtect, rfl⟩
  | fence _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 36, _, occursAtFence, rfl⟩
  | revoke _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 21, _, occursAtRevoke, rfl⟩
  | erase _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 13, _, occursAtErase, rfl⟩
  | clause _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 37, _, occursAtClause, rfl⟩
  | share _ _ _ => exact ⟨xShare, 0, _, _, _, xShare_consistent, 1, _, rfl, rfl⟩
  | devWrite _ _ => exact ⟨xDevW, 0, _, _, _, xDevW_consistent, 1, _, rfl, rfl⟩
  | drainDev _ => exact ⟨xDrainBoth, 0, _, _, _, xDrainBoth_consistent, 4, _, rfl, rfl⟩
  | drainDevTo _ _ _ => exact ⟨xDrainBoth, 0, _, _, _, xDrainBoth_consistent, 2, _, rfl, rfl⟩
  | flushDev _ _ _ => exact ⟨xFlush, 0, _, _, _, xFlush_consistent, 0, _, rfl, rfl⟩
  | tick _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 38, _, occursAtTick, rfl⟩
  | glitch _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 54, _, occursAtGlitch, rfl⟩
  | preempt _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 55, _, occursAtPreempt, rfl⟩
  | undRead _ _ => exact ⟨xUndR, 0, _, _, _, xUndR_consistent, 0, _, rfl, rfl⟩
  | undWrite _ _ => exact ⟨xUndW, 0, _, _, _, xUndW_consistent, 0, _, rfl, rfl⟩
  | undSet _ _ _ _ _ _ => exact ⟨xUndS, 0, _, _, _, xUndS_consistent, 0, _, rfl, rfl⟩
  | copyOut _ _ => exact ⟨xCopyO, 0, _, _, _, xCopyO_consistent, 0, _, rfl, rfl⟩
  | clockJump _ _ => exact ⟨xClockJ, 0, _, _, _, xClockJ_consistent, 0, _, rfl, rfl⟩
  | resetDev _ => exact ⟨xReset, 0, _, _, _, xReset_consistent, 0, _, rfl, rfl⟩
  | allocFresh _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨xFresh, 0, _, _, _, xFresh_consistent, 0, _, rfl, rfl⟩
  | crashWarm => exact ⟨xCrashW, 0, _, _, _, xCrashW_consistent, 0, _, rfl, rfl⟩
  | physObs _ _ => exact ⟨xPhysO, 0, _, _, _, xPhysO_consistent, 0, _, rfl, rfl⟩
  | undRegRead _ _ _ => exact ⟨xUndRR, 0, _, _, _, xUndRR_consistent, 0, _, rfl, rfl⟩
  | aliasPage _ _ _ => exact ⟨xAliasP, 0, _, _, _, xAliasP_consistent, 0, _, rfl, rfl⟩
  | physObsCF _ _ _ => exact ⟨xPhysCF, 0, _, _, _, xPhysCF_consistent, 0, _, rfl, rfl⟩
  | restore => exact (hre rfl).elim
  | hwFlip k v => exact (hflip k v rfl).elim
  | fork => exact (hfork rfl).elim
  | glitchPc _ _ _ _ _ _ => exact ⟨xGlitchPc, 0, _, _, _, xGlitchPc_consistent, 0, _, rfl, rfl⟩

/-- Well-formedness with a crash is satisfiable: the occurrence witness is well formed and its first event is a crash. -/
theorem wellFormed_erfuellbar : ∃ x : Execution, x.WellFormed ∧ ∃ k, x.event k = some .crash :=
  ⟨occursX, occursConsistent.wellFormed, 0, occursAtCrash⟩

end Gabbro.Core.Axiomatic

