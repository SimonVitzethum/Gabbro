module

public import Core.Trusted.Proofs.K3.M1.BigS.Slice2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Call-site facts for `bigTemplate` (assignment K3-W4): at every entry of `bigCallTable` the
  preceding instruction loads the call number into `.rax` and the entry itself is a system call
  (read off the segment slice, then the single entry of the segment template), and every system
  call entry of the template is at a call site (segment ranges, then the entry inside the
  segment).
-/

/-- At every call site of `bigTemplate`, the instruction before loads the call number into
    `.rax` and the site itself is a system call. -/
theorem big_call_facts : ∀ p ∈ bigCallTable,
    bigTemplate[p.1 - 1]? = some (S.SInstr.movRI .rax p.2, none) ∧
    (bigTemplate[p.1]?).map Prod.fst = some S.SInstr.syscall := by
  intro p hp
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffAllocFree1 + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_allocFree1 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffAllocFree1 + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_allocFree1 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffAllocFail + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_allocFail 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffAllocFail + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_allocFail 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffAccess + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_access 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffAccess + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_access 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffSwap + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_swap 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffSwap + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_swap 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffAllocFree2 + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_allocFree2 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffAllocFree2 + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_allocFree2 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffQuarantine + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_quarantine 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffQuarantine + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_quarantine 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffErase + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_erase 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffErase + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_erase 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffPersist + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_persist 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffPersist + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_persist 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffProtect + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_protect 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffProtect + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_protect 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffRevoke + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_revoke 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffRevoke + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_revoke 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffGrant + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_grant 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffGrant + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_grant 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffShare + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_share 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffShare + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_share 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffCtEq + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_ctEq 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffCtEq + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_ctEq 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffCtEq + 18]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_ctEq 18 (by omega)]
      rfl
    · show (bigTemplate[bigOffCtEq + 19]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_ctEq 19 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffGrant + 21]? = some (S.SInstr.movRI .rax 6, none)
      rw [big_slice_grant 21 (by omega)]
      rfl
    · show (bigTemplate[bigOffGrant + 22]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_grant 22 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffRevoke + 21]? = some (S.SInstr.movRI .rax 7, none)
      rw [big_slice_revoke 21 (by omega)]
      rfl
    · show (bigTemplate[bigOffRevoke + 22]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_revoke 22 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffReleased + 5]? = some (S.SInstr.movRI .rax 1, none)
      rw [big_slice_released 5 (by omega)]
      rfl
    · show (bigTemplate[bigOffReleased + 6]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_released 6 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffMac + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_mac 2 (by omega)]
      rfl
    · show (bigTemplate[bigOffMac + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_mac 3 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffAuth + 1]? = some (S.SInstr.movRI .rax 0, none)
      rw [big_slice_auth 1 (by omega)]
      rfl
    · show (bigTemplate[bigOffAuth + 2]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_auth 2 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffAuth + 10]? = some (S.SInstr.movRI .rax 1, none)
      rw [big_slice_auth 10 (by omega)]
      rfl
    · show (bigTemplate[bigOffAuth + 11]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_auth 11 (by omega)]
      rfl
  · refine ⟨?_, ?_⟩
    · show bigTemplate[bigOffTail + 0]? = some (S.SInstr.movRI .rax 4, none)
      rw [big_slice_tail 0 (by omega)]
      rfl
    · show (bigTemplate[bigOffTail + 1]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_tail 1 (by omega)]
      rfl

/-- Every system call of the `Branch` segment range is a call site (the segment has none). -/
theorem big_syscall_at_branch {a : Nat} (h1 : bigOffBranch ≤ a) (h2 : a < bigOffBranch + 12)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffBranch + k := ⟨a - bigOffBranch, by omega⟩
  rw [big_slice_branch k (by omega)] at h
  have hk : k < 12 := by omega
  interval_cases k <;> first
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the first `AllocFree` segment range is at its call site. -/
theorem big_syscall_at_allocFree1 {a : Nat} (h1 : bigOffAllocFree1 ≤ a)
    (h2 : a < bigOffAllocFree1 + 17)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAllocFree1 + k := ⟨a - bigOffAllocFree1, by omega⟩
  rw [big_slice_allocFree1 k (by omega)] at h
  have hk : k < 17 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `AllocFail` segment range is at its call site. -/
theorem big_syscall_at_allocFail {a : Nat} (h1 : bigOffAllocFail ≤ a)
    (h2 : a < bigOffAllocFail + 5)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAllocFail + k := ⟨a - bigOffAllocFail, by omega⟩
  rw [big_slice_allocFail k (by omega)] at h
  have hk : k < 5 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Access` segment range is at its call site. -/
theorem big_syscall_at_access {a : Nat} (h1 : bigOffAccess ≤ a) (h2 : a < bigOffAccess + 22)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAccess + k := ⟨a - bigOffAccess, by omega⟩
  rw [big_slice_access k (by omega)] at h
  have hk : k < 22 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Swap` segment range is at its call site. -/
theorem big_syscall_at_swap {a : Nat} (h1 : bigOffSwap ≤ a) (h2 : a < bigOffSwap + 25)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffSwap + k := ⟨a - bigOffSwap, by omega⟩
  rw [big_slice_swap k (by omega)] at h
  have hk : k < 25 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the second `AllocFree` segment range is at its call site. -/
theorem big_syscall_at_allocFree2 {a : Nat} (h1 : bigOffAllocFree2 ≤ a)
    (h2 : a < bigOffAllocFree2 + 17)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAllocFree2 + k := ⟨a - bigOffAllocFree2, by omega⟩
  rw [big_slice_allocFree2 k (by omega)] at h
  have hk : k < 17 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Quarantine` segment range is at its call site. -/
theorem big_syscall_at_quarantine {a : Nat} (h1 : bigOffQuarantine ≤ a)
    (h2 : a < bigOffQuarantine + 21)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffQuarantine + k := ⟨a - bigOffQuarantine, by omega⟩
  rw [big_slice_quarantine k (by omega)] at h
  have hk : k < 21 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Erase` segment range is at its call site. -/
theorem big_syscall_at_erase {a : Nat} (h1 : bigOffErase ≤ a) (h2 : a < bigOffErase + 20)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffErase + k := ⟨a - bigOffErase, by omega⟩
  rw [big_slice_erase k (by omega)] at h
  have hk : k < 20 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Persist` segment range is at its call site. -/
theorem big_syscall_at_persist {a : Nat} (h1 : bigOffPersist ≤ a)
    (h2 : a < bigOffPersist + 21)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffPersist + k := ⟨a - bigOffPersist, by omega⟩
  rw [big_slice_persist k (by omega)] at h
  have hk : k < 21 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (injection h with hh'
       cases hh'
       done)

/-- Every system call of the `Protect` segment range is at its call site. -/
theorem big_syscall_at_protect {a : Nat} (h1 : bigOffProtect ≤ a)
    (h2 : a < bigOffProtect + 21)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffProtect + k := ⟨a - bigOffProtect, by omega⟩
  rw [big_slice_protect k (by omega)] at h
  have hk : k < 21 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
theorem big_syscall_at_revoke {a : Nat} (h1 : bigOffRevoke ≤ a) (h2 : a < bigOffRevoke + 24)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffRevoke + k := ⟨a - bigOffRevoke, by omega⟩
  rw [big_slice_revoke k (by omega)] at h
  have hk : k < 24 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨7, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
theorem big_syscall_at_grant {a : Nat} (h1 : bigOffGrant ≤ a) (h2 : a < bigOffGrant + 24)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffGrant + k := ⟨a - bigOffGrant, by omega⟩
  rw [big_slice_grant k (by omega)] at h
  have hk : k < 24 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨6, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
theorem big_syscall_at_share {a : Nat} (h1 : bigOffShare ≤ a) (h2 : a < bigOffShare + 19)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffShare + k := ⟨a - bigOffShare, by omega⟩
  rw [big_slice_share k (by omega)] at h
  have hk : k < 19 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
theorem big_syscall_at_mac {a : Nat} (h1 : bigOffMac ≤ a) (h2 : a < bigOffMac + 23)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffMac + k := ⟨a - bigOffMac, by omega⟩
  rw [big_slice_mac k (by omega)] at h
  have hk : k < 23 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
         bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
         bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
         bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert,
         bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
    | (refine ⟨1, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
       simp only [bigCallTable, bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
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
  have ha : a < 386 := by
    by_contra hc
    have hnone : bigTemplate[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bigTemplate_length]; omega)
    rw [hnone] at h
    simp only [Option.map_none] at h
    cases h
  have hseg : (bigOffBranch ≤ a ∧ a < bigOffBranch + 12) ∨
      (bigOffAllocFree1 ≤ a ∧ a < bigOffAllocFree1 + 17) ∨
      (bigOffAllocFail ≤ a ∧ a < bigOffAllocFail + 5) ∨
      (bigOffAccess ≤ a ∧ a < bigOffAccess + 22) ∨
      (bigOffSwap ≤ a ∧ a < bigOffSwap + 25) ∨
      (bigOffAllocFree2 ≤ a ∧ a < bigOffAllocFree2 + 17) ∨
      (bigOffQuarantine ≤ a ∧ a < bigOffQuarantine + 21) ∨
      (bigOffErase ≤ a ∧ a < bigOffErase + 20) ∨
      (bigOffPersist ≤ a ∧ a < bigOffPersist + 21) ∨
      (bigOffProtect ≤ a ∧ a < bigOffProtect + 21) ∨
      (bigOffRevoke ≤ a ∧ a < bigOffRevoke + 24) ∨
      (bigOffGrant ≤ a ∧ a < bigOffGrant + 24) ∨
      (bigOffShare ≤ a ∧ a < bigOffShare + 19) ∨
      (bigOffCtEq ≤ a ∧ a < bigOffCtEq + 65) ∨
      (bigOffReleased ≤ a ∧ a < bigOffReleased + 7) ∨
      (bigOffHash ≤ a ∧ a < bigOffHash + 3) ∨
      (bigOffMac ≤ a ∧ a < bigOffMac + 23) ∨
      (bigOffFence ≤ a ∧ a < bigOffFence + 1) ∨
      (bigOffLock ≤ a ∧ a < bigOffLock + 3) ∨
      (bigOffMark ≤ a ∧ a < bigOffMark + 2) ∨
      (bigOffAssert ≤ a ∧ a < bigOffAssert + 2) ∨
      (bigOffSwitch ≤ a ∧ a < bigOffSwitch + 18) ∨
      (bigOffAuth ≤ a ∧ a < bigOffAuth + 12) ∨
      (bigOffTail ≤ a ∧ a < bigOffTail + 2) := by
    simp only [bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail]
    omega
  rcases hseg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first
    | exact big_syscall_at_branch h1 h2 h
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
