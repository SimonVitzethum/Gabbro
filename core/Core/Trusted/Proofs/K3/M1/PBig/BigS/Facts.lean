module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Slice2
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
  segment; the global statement is in `FactsB.lean`).
-/

/-- At every call site of `bigTemplate`, the instruction before loads the call number into
    `.rax` and the site itself is a system call. -/
theorem big_call_facts : ∀ p ∈ bigCallTable,
    bigTemplate[p.1 - 1]? = some (S.SInstr.movRI .rax p.2, none) ∧
    (bigTemplate[p.1]?).map Prod.fst = some S.SInstr.syscall := by
  intro p hp
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by
      show bigTemplate[bigOffCryptoWrap + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_cryptoWrap 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffCryptoWrap + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_cryptoWrap 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffCryptoWrap + 19]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_cryptoWrap 19 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffCryptoWrap + 20]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_cryptoWrap 20 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffCryptoWrap + 36]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_cryptoWrap 36 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffCryptoWrap + 37]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_cryptoWrap 37 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffAllocFree1 + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_allocFree1 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffAllocFree1 + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_allocFree1 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffAllocFail + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_allocFail 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffAllocFail + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_allocFail 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffAccess + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_access 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffAccess + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_access 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffSwap + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_swap 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffSwap + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_swap 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffAllocFree2 + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_allocFree2 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffAllocFree2 + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_allocFree2 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffQuarantine + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_quarantine 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffQuarantine + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_quarantine 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffErase + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_erase 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffErase + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_erase 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffPersist + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_persist 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffPersist + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_persist 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffProtect + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_protect 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffProtect + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_protect 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffRevoke + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_revoke 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffRevoke + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_revoke 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffGrant + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_grant 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffGrant + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_grant 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffShare + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_share 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffShare + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_share 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffCtEq + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_ctEq 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffCtEq + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_ctEq 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffCtEq + 18]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_ctEq 18 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffCtEq + 19]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_ctEq 19 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffRevoke + 21]? = some (S.SInstr.movRI .rax 7, none)
      rw [big_slice_revoke 21 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffRevoke + 22]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_revoke 22 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffGrant + 20]? = some (S.SInstr.movRI .rax 6, none)
      rw [big_slice_grant 20 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffGrant + 21]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_grant 21 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffShare + 20]? = some (S.SInstr.movRI .rax 6, none)
      rw [big_slice_share 20 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffShare + 21]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_share 21 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffShare + 22]? = some (S.SInstr.movRI .rax 7, none)
      rw [big_slice_share 22 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffShare + 23]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_share 23 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffReleased + 5]? = some (S.SInstr.movRI .rax 1, none)
      rw [big_slice_released 5 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffReleased + 6]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_released 6 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffMac + 2]? = some (S.SInstr.movRI .rax 2, none)
      rw [big_slice_mac 2 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffMac + 3]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_mac 3 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffAuth + 1]? = some (S.SInstr.movRI .rax 0, none)
      rw [big_slice_auth 1 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffAuth + 2]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_auth 2 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffAuth + 10]? = some (S.SInstr.movRI .rax 1, none)
      rw [big_slice_auth 10 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffAuth + 11]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_auth 11 (by omega)]; rfl⟩
  · exact ⟨by
      show bigTemplate[bigOffTail + 0]? = some (S.SInstr.movRI .rax 4, none)
      rw [big_slice_tail 0 (by omega)]; rfl,
    by
      show (bigTemplate[bigOffTail + 1]?).map Prod.fst = some S.SInstr.syscall
      rw [big_slice_tail 1 (by omega)]; rfl⟩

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

/-- Every system call of the `CryptoWrap` segment range is at its call site (the three map
    calls). -/
theorem big_syscall_at_cryptoWrap {a : Nat} (h1 : bigOffCryptoWrap ≤ a)
    (h2 : a < bigOffCryptoWrap + 56)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffCryptoWrap + k := ⟨a - bigOffCryptoWrap, by omega⟩
  rw [big_slice_cryptoWrap k (by omega)] at h
  have hk : k < 56 := by omega
  interval_cases k <;> first
    | (refine ⟨2, ?_⟩
       simp only [bigCallTable, bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail,
         bigOffAccess, bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase,
         bigOffPersist, bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq,
         bigOffReleased, bigOffHash, bigOffMac, bigOffFence, bigOffLock, bigOffMark,
         bigOffAssert, bigOffSwitch, bigOffAuth, bigOffTail, List.mem_cons, List.mem_singleton,
         List.not_mem_nil, or_false, Prod.mk.injEq, eq_self_iff_true, true_and, true_or,
         or_true] <;> omega)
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

/-- Every system call of the `Access` segment range is at its call site. -/
theorem big_syscall_at_access {a : Nat} (h1 : bigOffAccess ≤ a) (h2 : a < bigOffAccess + 22)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffAccess + k := ⟨a - bigOffAccess, by omega⟩
  rw [big_slice_access k (by omega)] at h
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

/-- Every system call of the `Quarantine` segment range is at its call site. -/
theorem big_syscall_at_quarantine {a : Nat} (h1 : bigOffQuarantine ≤ a)
    (h2 : a < bigOffQuarantine + 20)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffQuarantine + k := ⟨a - bigOffQuarantine, by omega⟩
  rw [big_slice_quarantine k (by omega)] at h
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

/-- Every system call of the `Erase` segment range is at its call site. -/
theorem big_syscall_at_erase {a : Nat} (h1 : bigOffErase ≤ a) (h2 : a < bigOffErase + 20)
    (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  obtain ⟨k, rfl⟩ : ∃ k, a = bigOffErase + k := ⟨a - bigOffErase, by omega⟩
  rw [big_slice_erase k (by omega)] at h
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

end Gabbro.Core.Goal.M1
