module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery

/- The device, drain and flush witness runs occur consistently, and every event occurs,
   split out of `OccursEvery` for size. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The one-event run of a device write. -/
def xDevW : Execution :=
  Execution.ofList [.devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩] (fun _ => 0)

/-- The only event of the device-write run is at index `0`. -/
theorem xDevW_cases : ∀ i (e : Ev), xDevW.event i = some e →
    i = 0 ∧ e = .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩ := by
  intro i e h
  have h' : ([.devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩] : List Ev)[i]? =
      some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The device-write run is consistent. -/
theorem xDevW_consistent : Consistent xDevW (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xDevW_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rfl rfl rfl rfl rfl

/-- The one-event run of a device drain. -/
def xDrain : Execution := Execution.ofList [.drainDev 0] (fun _ => 0)

/-- The only event of the drain run is at index `0`. -/
theorem xDrain_cases : ∀ i (e : Ev), xDrain.event i = some e → i = 0 ∧ e = .drainDev 0 := by
  intro i e h
  have h' : ([.drainDev 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The drain run is consistent. -/
theorem xDrain_consistent : Consistent xDrain (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xDrain_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rfl rfl rfl rfl rfl

/-- The one-event run of a translation-cache flush. -/
def xFlush : Execution := Execution.ofList [.flushDev 0 0 0] (fun _ => 0)

/-- The only event of the flush run is at index `0`. -/
theorem xFlush_cases : ∀ i (e : Ev), xFlush.event i = some e → i = 0 ∧ e = .flushDev 0 0 0 := by
  intro i e h
  have h' : ([.flushDev 0 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The flush run is consistent. -/
theorem xFlush_consistent : Consistent xFlush (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xFlush_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rfl rfl rfl rfl rfl

/-- Every kind of event occurs in a consistent run. -/
theorem everyEventOccurs : EveryEventOccurs := by
  intro e
  cases e with
  | alloc _ _ _ _ _ _ _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 1, _, occursAtAlloc, rfl⟩
  | allocFail _ _ _ _ _ _ _ _ => exact ⟨xAF, 0, (fun _ => some 0), (fun _ => true), (fun _ => false), xAF_consistent, 0, _, occursAtAllocFail, rfl⟩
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
  | spawn _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 25, _, occursAtSpawn, rfl⟩
  | join _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 28, _, occursAtJoin, rfl⟩
  | switchDomain _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 49, _, occursAtSwitchDomain, rfl⟩
  | clockRead _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 31, _, occursAtClockRead, rfl⟩
  | crypto _ _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 16, _, occursAtCrypto, rfl⟩
  | wrap _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 15, _, occursAtWrap, rfl⟩
  | lockAcquire _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 32, _, occursAtLockAcquire, rfl⟩
  | lockRelease _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 33, _, occursAtLockRelease, rfl⟩
  | ask _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 24, _, occursAtAsk, rfl⟩
  | ctEq _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 34, _, occursAtCtEq, rfl⟩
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
  | devWrite _ _ => exact ⟨xDevW, 0, _, _, _, xDevW_consistent, 0, _, rfl, rfl⟩
  | drainDev _ => exact ⟨xDrain, 0, _, _, _, xDrain_consistent, 0, _, rfl, rfl⟩
  | flushDev _ _ _ => exact ⟨xFlush, 0, _, _, _, xFlush_consistent, 0, _, rfl, rfl⟩
  | tick _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 38, _, occursAtTick, rfl⟩
  | glitch _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 54, _, occursAtGlitch, rfl⟩
  | preempt _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 55, _, occursAtPreempt, rfl⟩

/-- Well-formedness with a crash is satisfiable: the occurrence witness is well formed and its first event is a crash. -/
theorem wellFormed_erfuellbar : ∃ x : Execution, x.WellFormed ∧ ∃ k, x.event k = some .crash :=
  ⟨occursX, occursConsistent.wellFormed, 0, occursAtCrash⟩

end Gabbro.Core.Axiomatic

end Gabbro.Core.Axiomatic
