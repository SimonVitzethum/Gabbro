module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent

/-
  Every kind of event occurs in a consistent run: the witness run is consistent and holds each of the
  32 event constructors at a known index, so every event shares its constructor index with an event of
  that run.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem occursAtCrash : occursX.event 0 = some .crash := rfl

theorem occursAtAlloc : occursX.event 1 = some (.alloc 0 100 1 0 0 0 .data 0 0) := rfl

theorem occursAtAccess : occursX.event 11 = some (.access occursH0 occursRead none 0) := rfl

theorem occursAtPersist : occursX.event 12 = some (.persist 0 occursH0) := rfl

theorem occursAtErase : occursX.event 13 = some (.erase 0 occursHe) := rfl

theorem occursAtGrant : occursX.event 14 = some (.grant 0 3 occursH1 none) := rfl

theorem occursAtWrap : occursX.event 15 = some (.wrap 0 occursHkey 100) := rfl

theorem occursAtCrypto : occursX.event 16 = some (.crypto 0 occursHkey none 5 none 0) := rfl

theorem occursAtDevicePhase : occursX.event 17 = some (.devicePhase 0 500 1) := rfl

theorem occursAtProtect : occursX.event 18 = some (.protect 0 occursHp 0) := rfl

theorem occursAtQuarantine : occursX.event 19 = some (.quarantine 0 occursHq) := rfl

theorem occursAtFree : occursX.event 20 = some (.free 0 occursHf 0) := rfl

theorem occursAtRevoke : occursX.event 21 = some (.revoke 0 occursHr) := rfl

theorem occursAtTakeBack : occursX.event 22 = some (.takeBack 0 occursHtb) := rfl

theorem occursAtSend : occursX.event 23 = some (.send 0 ⟨0, 0, 0⟩ 0 false none) := rfl

theorem occursAtAsk : occursX.event 24 = some (.ask 0 11) := rfl

theorem occursAtSpawn : occursX.event 25 = some (.spawn 0 1 7) := rfl

theorem occursAtRecv : occursX.event 26 = some (.recv 1 ⟨11, 0, 0⟩) := rfl

theorem occursAtEndCtx : occursX.event 27 = some (.endCtx 2) := rfl

theorem occursAtJoin : occursX.event 28 = some (.join 0 2) := rfl

theorem occursAtEndCtx99 : occursX.event 29 = some (.endCtx 99) := rfl

theorem occursAtSwitchDomain : occursX.event 30 = some (.switchDomain 0 1) := rfl

theorem occursAtClockRead : occursX.event 31 = some (.clockRead 0 0) := rfl

theorem occursAtLockAcquire : occursX.event 32 = some (.lockAcquire 0 0 5) := rfl

theorem occursAtLockRelease : occursX.event 33 = some (.lockRelease 0 0) := rfl

theorem occursAtCtEq : occursX.event 34 = some (.ctEq 0 100 100 0) := rfl

theorem occursAtBarrier : occursX.event 35 = some (.barrier 5 7 0) := rfl

theorem occursAtArrive : occursX.event 42 = some (.arrive 5 7 1) := rfl

theorem occursAtDeclare : occursX.event 36 = some (.declare 0 3) := rfl

theorem occursAtJump : occursX.event 37 = some (.jump 0 3) := rfl

theorem occursAtFence : occursX.event 38 = some (.fence 0 .na) := rfl

theorem occursAtSuspend : occursX.event 39 = some (.suspend 6) := rfl

theorem occursAtResume : occursX.event 40 = some (.resume 6 0) := rfl

theorem occursAtStopCore : occursX.event 41 = some (.stopCore 6 0) := rfl

/-- Every kind of event occurs in a consistent run. -/
theorem everyEventOccurs : EveryEventOccurs := by
  intro e
  cases e with
  | alloc _ _ _ _ _ _ _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 1, _, occursAtAlloc, rfl⟩
  | free _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 20, _, occursAtFree, rfl⟩
  | access _ _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 11, _, occursAtAccess, rfl⟩
  | send _ _ _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 23, _, occursAtSend, rfl⟩
  | recv _ _ => exact ⟨occursX, 0, _, occursConsistent, 26, _, occursAtRecv, rfl⟩
  | grant _ _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 14, _, occursAtGrant, rfl⟩
  | quarantine _ _ => exact ⟨occursX, 0, _, occursConsistent, 19, _, occursAtQuarantine, rfl⟩
  | endCtx _ => exact ⟨occursX, 0, _, occursConsistent, 27, _, occursAtEndCtx, rfl⟩
  | spawn _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 25, _, occursAtSpawn, rfl⟩
  | join _ _ => exact ⟨occursX, 0, _, occursConsistent, 28, _, occursAtJoin, rfl⟩
  | switchDomain _ _ => exact ⟨occursX, 0, _, occursConsistent, 30, _, occursAtSwitchDomain, rfl⟩
  | clockRead _ _ => exact ⟨occursX, 0, _, occursConsistent, 31, _, occursAtClockRead, rfl⟩
  | crypto _ _ _ _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 16, _, occursAtCrypto, rfl⟩
  | wrap _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 15, _, occursAtWrap, rfl⟩
  | lockAcquire _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 32, _, occursAtLockAcquire, rfl⟩
  | lockRelease _ _ => exact ⟨occursX, 0, _, occursConsistent, 33, _, occursAtLockRelease, rfl⟩
  | ask _ _ => exact ⟨occursX, 0, _, occursConsistent, 24, _, occursAtAsk, rfl⟩
  | devicePhase _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 17, _, occursAtDevicePhase, rfl⟩
  | suspend _ => exact ⟨occursX, 0, _, occursConsistent, 39, _, occursAtSuspend, rfl⟩
  | resume _ _ => exact ⟨occursX, 0, _, occursConsistent, 40, _, occursAtResume, rfl⟩
  | stopCore _ _ => exact ⟨occursX, 0, _, occursConsistent, 41, _, occursAtStopCore, rfl⟩
  | persist _ _ => exact ⟨occursX, 0, _, occursConsistent, 12, _, occursAtPersist, rfl⟩
  | crash => exact ⟨occursX, 0, _, occursConsistent, 0, _, occursAtCrash, rfl⟩
  | ctEq _ _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 34, _, occursAtCtEq, rfl⟩
  | barrier _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 35, _, occursAtBarrier, rfl⟩
  | arrive _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 42, _, occursAtArrive, rfl⟩
  | protect _ _ _ => exact ⟨occursX, 0, _, occursConsistent, 18, _, occursAtProtect, rfl⟩
  | declare _ _ => exact ⟨occursX, 0, _, occursConsistent, 36, _, occursAtDeclare, rfl⟩
  | jump _ _ => exact ⟨occursX, 0, _, occursConsistent, 37, _, occursAtJump, rfl⟩
  | fence _ _ => exact ⟨occursX, 0, _, occursConsistent, 38, _, occursAtFence, rfl⟩
  | revoke _ _ => exact ⟨occursX, 0, _, occursConsistent, 21, _, occursAtRevoke, rfl⟩
  | erase _ _ => exact ⟨occursX, 0, _, occursConsistent, 13, _, occursAtErase, rfl⟩
  | takeBack _ _ => exact ⟨occursX, 0, _, occursConsistent, 22, _, occursAtTakeBack, rfl⟩

end Gabbro.Core.Axiomatic
