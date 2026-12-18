module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAuxA
public import Core.Trusted.Proofs.K3.Goal.FreeMem.FreeMemRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Control-invariant preservation for `p_mem` from a free start: the canonical lemmas of
  `MemAuxA` over `MemCtlInv`, with the register components that are free in
  `MemCtlInvFree` discharged by `True`. The reference-step lemmas over `MemRefInv` are
  reused unchanged.
-/

/-- Setting a register to a word of label `0` and advancing keeps the free-start control
    invariant. -/
theorem memCtlInvFree_set_next_zero {l : Ctl} (hl : MemCtlInvFree l) {r v : Nat} :
    MemCtlInvFree (l.set r v 0).next := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, -, hcapLab, -, -, -, -⟩ := hl
  refine ⟨?_, ?_, hmsg, hmsgLab, htaken, hctl, True.intro, hcapLab, True.intro,
    True.intro, True.intro, True.intro⟩
  · intro x
    show upd l.lab r 0 x = 0
    by_cases hx : x = r
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hlab x
  · intro x
    show upd l.rel r false x = false
    by_cases hx : x = r
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hrel x

/-- Advancing the address keeps the free-start control invariant. -/
theorem memCtlInvFree_next {l : Ctl} (hl : MemCtlInvFree l) : MemCtlInvFree l.next :=
  hl

/-- Putting a handle in register `1` with label `0` and advancing keeps the free-start
    control invariant. -/
theorem memCtlInvFree_allocCtl {l : Ctl} {cap : Cap} {cl : Nat} (hl : MemCtlInvFree l)
    (hcl : cl = 0) : MemCtlInvFree ((l.withCap 1 cap).withCapLab 1 cl) := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, -, hcapLab, -, -, -, -⟩ := hl
  refine ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, True.intro, ?_, True.intro,
    True.intro, True.intro, True.intro⟩
  intro x
  show upd l.capLab 1 cl x = 0
  by_cases hx : x = 1
  · rw [hx, updAtSelf]
    exact hcl
  · rw [updAtOther _ _ hx]
    exact hcapLab x

/-- Putting a handle in register `1` with label `0` and a status in register `8` with
    label `0` keeps the free-start control invariant. -/
theorem memCtlInvFree_allocS {l : Ctl} {cap : Cap} {cl nv : Nat} (hl : MemCtlInvFree l)
    (hcl : cl = 0) : MemCtlInvFree (((l.withCap 1 cap).withCapLab 1 cl).set 8 nv 0) := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, -, hcapLab, -, -, -, -⟩ := hl
  refine ⟨?_, ?_, hmsg, hmsgLab, htaken, hctl, True.intro, ?_, True.intro, True.intro,
    True.intro, True.intro⟩
  · intro x
    show upd l.lab 8 0 x = 0
    by_cases hx : x = 8
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hlab x
  · intro x
    show upd l.rel 8 false x = false
    by_cases hx : x = 8
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hrel x
  · intro x
    show upd l.capLab 1 cl x = 0
    by_cases hx : x = 1
    · rw [hx, updAtSelf]
      exact hcl
    · rw [updAtOther _ _ hx]
      exact hcapLab x

/-- Opening a branch on a register of label `0` keeps the free-start control invariant. -/
theorem memCtlInvFree_branched {l : Ctl} (hl : MemCtlInvFree l) {r t : Nat} :
    MemCtlInvFree (l.branched r t) := by
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctl, -, hcapLab, -, -, -, -⟩ := hl
  refine ⟨hlab, hrel, hmsg, hmsgLab, htaken, ?_, True.intro, hcapLab, True.intro,
    True.intro, True.intro, True.intro⟩
  intro e he
  change e ∈ (l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0, l.pc) ::
    l.ctl.filter (fun e => e.2 != l.pc) at he
  simp only [List.mem_cons, List.mem_filter] at he
  rcases he with rfl | ⟨he1, -⟩
  · show l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0 = 0
    rw [hlab r]
    cases hf : l.ctl.find? (fun e => e.2 == l.pc) with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      exact joinLabel_zero_zero
    | some f =>
      have hfmem : f ∈ l.ctl := List.mem_of_find?_eq_some hf
      have hf1 : f.1 = 0 := hctl f hfmem
      simp only [Option.map_some, Option.getD_some, hf1]
      exact joinLabel_zero_zero
  · exact hctl e he1

end Gabbro.Core.Goal.M1.Inout
