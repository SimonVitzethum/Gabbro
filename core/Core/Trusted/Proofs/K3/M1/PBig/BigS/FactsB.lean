module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Facts
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The remaining segmentwise system-call positions of `bigTemplate` and the global statement
  that every system call entry is at a call site (assignment K3-W4); see `Facts.lean`.
-/

/-- Every system call of the `Protect` segment range is at its call site. -/
theorem big_syscall_at_protect {a : Nat} (h1 : bigOffProtect ≤ a)
    (h2 : a < bigOffProtect + 20)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffProtect + k := ⟨a - bigOffProtect, by omega⟩
  rw [big_slice_protect k (by omega)] at h
  have hk : k < 20 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Revoke` segment range is at a call site (map `2` or revoke `7`). -/
theorem big_syscall_at_revoke {a : Nat} (h1 : bigOffRevoke ≤ a) (h2 : a < bigOffRevoke + 23)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffRevoke + k := ⟨a - bigOffRevoke, by omega⟩
  rw [big_slice_revoke k (by omega)] at h
  have hk : k < 23 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨7, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Grant` segment range is at a call site (map `2` or grant `6`). -/
theorem big_syscall_at_grant {a : Nat} (h1 : bigOffGrant ≤ a) (h2 : a < bigOffGrant + 22)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffGrant + k := ⟨a - bigOffGrant, by omega⟩
  rw [big_slice_grant k (by omega)] at h
  have hk : k < 22 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨6, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Share` segment range is at its call site. -/
theorem big_syscall_at_share {a : Nat} (h1 : bigOffShare ≤ a) (h2 : a < bigOffShare + 24)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffShare + k := ⟨a - bigOffShare, by omega⟩
  rw [big_slice_share k (by omega)] at h
  have hk : k < 24 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨6, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨7, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `CtEq` segment range is at a call site (both map calls). -/
theorem big_syscall_at_ctEq {a : Nat} (h1 : bigOffCtEq ≤ a) (h2 : a < bigOffCtEq + 65)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffCtEq + k := ⟨a - bigOffCtEq, by omega⟩
  rw [big_slice_ctEq k (by omega)] at h
  have hk : k < 65 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Released` segment range is at its call site. -/
theorem big_syscall_at_released {a : Nat} (h1 : bigOffReleased ≤ a)
    (h2 : a < bigOffReleased + 7)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffReleased + k := ⟨a - bigOffReleased, by omega⟩
  rw [big_slice_released k (by omega)] at h
  have hk : k < 7 := by omega
  interval_cases k <;> first
    | (refine ⟨1, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Hash` segment range is a call site (the segment has none). -/
theorem big_syscall_at_hash {a : Nat} (h1 : bigOffHash ≤ a) (h2 : a < bigOffHash + 3)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffHash + k := ⟨a - bigOffHash, by omega⟩
  rw [big_slice_hash k (by omega)] at h
  have hk : k < 3 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Mac` segment range is at its call site. -/
theorem big_syscall_at_mac {a : Nat} (h1 : bigOffMac ≤ a) (h2 : a < bigOffMac + 20)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffMac + k := ⟨a - bigOffMac, by omega⟩
  rw [big_slice_mac k (by omega)] at h
  have hk : k < 20 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Fence` segment range is a call site (the segment has none). -/
theorem big_syscall_at_fence {a : Nat} (h1 : bigOffFence ≤ a) (h2 : a < bigOffFence + 1)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffFence + k := ⟨a - bigOffFence, by omega⟩
  rw [big_slice_fence k (by omega)] at h
  have hk : k < 1 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Lock` segment range is a call site (the segment has none). -/
theorem big_syscall_at_lock {a : Nat} (h1 : bigOffLock ≤ a) (h2 : a < bigOffLock + 3)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffLock + k := ⟨a - bigOffLock, by omega⟩
  rw [big_slice_lock k (by omega)] at h
  have hk : k < 3 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Mark` segment range is a call site (the segment has none). -/
theorem big_syscall_at_mark {a : Nat} (h1 : bigOffMark ≤ a) (h2 : a < bigOffMark + 2)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffMark + k := ⟨a - bigOffMark, by omega⟩
  rw [big_slice_mark k (by omega)] at h
  have hk : k < 2 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Assert` segment range is a call site (the segment has none). -/
theorem big_syscall_at_assert {a : Nat} (h1 : bigOffAssert ≤ a) (h2 : a < bigOffAssert + 2)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAssert + k := ⟨a - bigOffAssert, by omega⟩
  rw [big_slice_assert k (by omega)] at h
  have hk : k < 2 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Switch` segment range is a call site (the segment has none). -/
theorem big_syscall_at_switch {a : Nat} (h1 : bigOffSwitch ≤ a) (h2 : a < bigOffSwitch + 18)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffSwitch + k := ⟨a - bigOffSwitch, by omega⟩
  rw [big_slice_switch k (by omega)] at h
  have hk : k < 18 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Auth` segment range is at a call site (input `0` or output `1`). -/
theorem big_syscall_at_auth {a : Nat} (h1 : bigOffAuth ≤ a) (h2 : a < bigOffAuth + 12)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAuth + k := ⟨a - bigOffAuth, by omega⟩
  rw [big_slice_auth k (by omega)] at h
  have hk : k < 12 := by omega
  interval_cases k <;> first
    | (refine ⟨0, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨1, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Tail` segment range is at its call site. -/
theorem big_syscall_at_tail {a : Nat} (h1 : bigOffTail ≤ a) (h2 : a < bigOffTail + 2)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffTail + k := ⟨a - bigOffTail, by omega⟩
  rw [big_slice_tail k (by omega)] at h
  have hk : k < 2 := by omega
  interval_cases k <;> first
    | (refine ⟨4, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call entry of `bigTemplate` is at a call site. -/
theorem big_syscall_at {a : Nat} (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  have ha : a < 439 := by
    by_contra hc
    have hnone : bigTemplate[a]? = none :=
      List.getElem?_eq_none_iff.mpr (bigTemplate_length.le.trans (Nat.le_of_not_lt hc))
    rw [hnone] at h
    simp only [Option.map_none] at h
    cases h
  have hseg : (bigOffBranch ≤ a ∧ a < bigOffBranch + 12) ∨
      (bigOffCryptoWrap ≤ a ∧ a < bigOffCryptoWrap + 56) ∨
      (bigOffAllocFree1 ≤ a ∧ a < bigOffAllocFree1 + 17) ∨
      (bigOffAllocFail ≤ a ∧ a < bigOffAllocFail + 5) ∨
      (bigOffAccess ≤ a ∧ a < bigOffAccess + 22) ∨
      (bigOffSwap ≤ a ∧ a < bigOffSwap + 25) ∨
      (bigOffAllocFree2 ≤ a ∧ a < bigOffAllocFree2 + 17) ∨
      (bigOffQuarantine ≤ a ∧ a < bigOffQuarantine + 20) ∨
      (bigOffErase ≤ a ∧ a < bigOffErase + 20) ∨
      (bigOffPersist ≤ a ∧ a < bigOffPersist + 21) ∨
      (bigOffProtect ≤ a ∧ a < bigOffProtect + 20) ∨
      (bigOffRevoke ≤ a ∧ a < bigOffRevoke + 23) ∨
      (bigOffGrant ≤ a ∧ a < bigOffGrant + 22) ∨
      (bigOffShare ≤ a ∧ a < bigOffShare + 24) ∨
      (bigOffCtEq ≤ a ∧ a < bigOffCtEq + 65) ∨
      (bigOffReleased ≤ a ∧ a < bigOffReleased + 7) ∨
      (bigOffHash ≤ a ∧ a < bigOffHash + 3) ∨
      (bigOffMac ≤ a ∧ a < bigOffMac + 20) ∨
      (bigOffFence ≤ a ∧ a < bigOffFence + 1) ∨
      (bigOffLock ≤ a ∧ a < bigOffLock + 3) ∨
      (bigOffMark ≤ a ∧ a < bigOffMark + 2) ∨
      (bigOffAssert ≤ a ∧ a < bigOffAssert + 2) ∨
      (bigOffSwitch ≤ a ∧ a < bigOffSwitch + 18) ∨
      (bigOffAuth ≤ a ∧ a < bigOffAuth + 12) ∨
      (bigOffTail ≤ a ∧ a < bigOffTail + 2) := by
    simp only [bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail]
    omega
  rcases hseg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first
    | exact big_syscall_at_branch h1 h2 h
    | exact big_syscall_at_cryptoWrap h1 h2 h
    | exact big_syscall_at_allocFree1 h1 h2 h
    | exact big_syscall_at_allocFail h1 h2 h
    | exact big_syscall_at_access h1 h2 h
    | exact big_syscall_at_swap h1 h2 h
    | exact big_syscall_at_allocFree2 h1 h2 h
    | exact big_syscall_at_quarantine h1 h2 h
    | exact big_syscall_at_erase h1 h2 h
    | exact big_syscall_at_persist h1 h2 h
    | exact big_syscall_at_protect h1 h2 h
    | exact big_syscall_at_revoke h1 h2 h
    | exact big_syscall_at_grant h1 h2 h
    | exact big_syscall_at_share h1 h2 h
    | exact big_syscall_at_ctEq h1 h2 h
    | exact big_syscall_at_released h1 h2 h
    | exact big_syscall_at_hash h1 h2 h
    | exact big_syscall_at_mac h1 h2 h
    | exact big_syscall_at_fence h1 h2 h
    | exact big_syscall_at_lock h1 h2 h
    | exact big_syscall_at_mark h1 h2 h
    | exact big_syscall_at_assert h1 h2 h
    | exact big_syscall_at_switch h1 h2 h
    | exact big_syscall_at_auth h1 h2 h
    | exact big_syscall_at_tail h1 h2 h

end Gabbro.Core.Goal.M1
