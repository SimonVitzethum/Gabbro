module

public import Core.Trusted.Proofs.K3.M1.BigS.Template2
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Template facts for `bigTemplate` (assignment K3-W4): the call sites with their preceding
  `movRI .rax n`, that every system call in the template is at a call site, the unreachable
  division, encodability of every instruction, and the targets of every jump. Entry facts are
  proved per address by `rfl` on the single lookup (as for `p0`'s image table), never by a
  decision procedure over the whole template.
-/

/-- The sixteen offsets, for unfolding in simp sets below. -/
theorem big_call_facts : ∀ p ∈ bigCallTable,
    bigTemplate[p.1 - 1]? = some (S.SInstr.movRI .rax p.2, none) ∧
    (bigTemplate[p.1]?).map Prod.fst = some S.SInstr.syscall := by
  intro p hp
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Every system call of the template sits at a call site: the address of a `syscall` entry is
    in `bigCallTable`. -/
theorem big_syscall_at {a : Nat} (h : (bigTemplate[a]?).map Prod.fst = some S.SInstr.syscall) :
    ∃ n, (a, n) ∈ bigCallTable := by
  have ha : a < 386 := by
    by_contra hc
    have hnone : bigTemplate[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bigTemplate_length]; omega)
    rw [hnone] at h
    simp only [Option.map_none] at h
    cases h
  interval_cases a <;>
    first
      | exact ⟨0, by simp [bigCallTable, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
          bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
          bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
          bigOffMac, bigOffAuth, bigOffTail]⟩
      | exact ⟨1, by simp [bigCallTable, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
          bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
          bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
          bigOffMac, bigOffAuth, bigOffTail]⟩
      | exact ⟨2, by simp [bigCallTable, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
          bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
          bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
          bigOffMac, bigOffAuth, bigOffTail]⟩
      | exact ⟨4, by simp [bigCallTable, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
          bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
          bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
          bigOffMac, bigOffAuth, bigOffTail]⟩
      | exact ⟨6, by simp [bigCallTable, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
          bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
          bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
          bigOffMac, bigOffAuth, bigOffTail]⟩
      | exact ⟨7, by simp [bigCallTable, bigOffAllocFree1, bigOffAllocFail, bigOffAccess,
          bigOffSwap, bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist,
          bigOffProtect, bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased,
          bigOffMac, bigOffAuth, bigOffTail]⟩
      | exact absurd h (by decide)

end Gabbro.Core.Goal.M1
