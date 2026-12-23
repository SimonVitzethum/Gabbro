module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursShare
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  The occurrence indices of the shared witness execution, split out of `OccursEvery` for size.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref


theorem occursAtAlloc : occursX.event 1 = some (.alloc 0 100 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl

theorem occursAtAccess : occursX.event 11 = some (.access occursH0 occursRead none 0) := rfl

theorem occursAtErase : occursX.event 13 = some (.erase 0 occursHe) := rfl

theorem occursAtGrant : occursX.event 14 = some (.grant 0 0 occursH1 none 0) := rfl

theorem occursAtWrap : occursX.event 15 = some (.wrap 0 occursHkey 100) := rfl

theorem occursAtCrypto : occursX.event 16 = some (.crypto 0 occursHkey none 5 none 0 none) := rfl

theorem occursAtProtect : occursX.event 18 = some (.protect 0 occursHp 0) := rfl

theorem occursAtQuarantine : occursX.event 19 = some (.quarantine 0 occursHq 0) := rfl

theorem occursAtFree : occursX.event 20 = some (.free 0 occursHf 0 0) := rfl

theorem occursAtRevoke : occursX.event 21 = some (.revoke 0 occursHr 0) := rfl

theorem occursAtSend : occursX.event 23 = some (.send 0 ⟨0, 0, 0⟩ 0 false none) := rfl

theorem occursAtAsk : occursX.event 24 = some (.ask 0 11) := rfl

theorem occursAtSpawn : occursX.event 25 = some (.spawn 0 1 0) := rfl

theorem occursAtRecv : occursX.event 26 = some (.recv 0 ⟨11, 0, 0⟩) := rfl

theorem occursAtEndCtx : occursX.event 27 = some (.endCtx 2 0) := rfl

theorem occursAtJoin : occursX.event 28 = some (.join 0 2) := rfl

theorem occursAtEndCtx99 : occursX.event 29 = some (.endCtx 99 0) := rfl

theorem occursAtSwitchDomain : occursX.event 49 = some (.switchDomain 0 1 0) := rfl

theorem occursAtClockRead : occursX.event 31 = some (.clockRead 0 0) := rfl

theorem occursAtLockAcquire : occursX.event 32 = some (.lockAcquire 0 0 5) := rfl

theorem occursAtLockRelease : occursX.event 33 = some (.lockRelease 0 0) := rfl

theorem occursAtCtEq : occursX.event 34 = some (.ctEq 0 occursH0 occursH0 0 none none none) := rfl
theorem occursAtCrash : occursX.event 0 = some .crash := rfl
theorem occursAtPersist : occursX.event 12 = some (.persist 0 occursH0) := rfl
theorem occursAtMark : occursX.event 39 = some (.mark 0 9) := rfl
theorem occursAtRequire : occursX.event 40 = some (.require 0 9) := rfl

theorem occursAtFence : occursX.event 36 = some (.fence 0 .na) := rfl
theorem occursAtClause : occursX.event 37 = some (.clause 0 true) := rfl
theorem occursAtFault : occursX.event 41 = some (.fault 1000 0) := rfl
theorem occursAtLockWait : occursX.event 30 = some (.lockWait 0 0) := rfl
theorem occursAtTick : occursX.event 38 = some (.tick 0 0 false) := rfl
theorem occursAtTouch : occursX.event 50 = some (.touch 0 0 0) := rfl
theorem occursAtSpec : occursX.event 51 = some (.spec 0 0 0 0 0 [] 0) := rfl
theorem occursAtNoise : occursX.event 52 = some (.noise 0 0) := rfl

theorem occursAtWriteBack : occursX.event 53 = some (.writeBack 1000) := rfl

theorem occursAtGlitch : occursX.event 54 = some (.glitch 0 0 0 0 ⟨0, 0, false⟩) := rfl

theorem occursAtPreempt : occursX.event 55 = some (.preempt 0 1 [] 0) := rfl

end Gabbro.Core.Axiomatic
