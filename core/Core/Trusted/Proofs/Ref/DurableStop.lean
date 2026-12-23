module

public import Core.Trusted.Proofs.Ref.Satisfiable.Secret

/-
  A program with secret data in the durable region stops cleanly without erasing it: the durable cell stays in place,
  live, labelled and unheld, as a crash leaves it (`durableRun_stops`). Its free and a change of domain keep their
  obligations: the free erases first, and no context leaves its domain while it owes the durable cell.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The start with the durable region of the one word `1`. -/
def durableStart : State := State.empty (fun _ => 0) (some (1, 1))

/-- Context `0` creates the durable cell at the secret label `1` and writes a secret into it. -/
def durableSetup : Run :=
  [.alloc 0 1 1 1 .data 0 0 secretLayout false 0, .access 0 secretCap secretEv none 0]

theorem durableSetup_owes (t : Run) : Owes durableStart (durableSetup ++ t) 2 0 secretCap := by
  refine Owes.used (k := 1) (st := .access 0 secretCap secretEv none 0)
    (cell := ⟨1, 0, 0, 1, .data, 0, .live, secretLayout, false⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact Or.inl ⟨_, rfl, rfl⟩
  · rfl
  · rfl
  · exact List.mem_cons_self
  · rfl

/-- The clean stop with the secret in place is leak free, keeps erasure, and leaves the cell live at its label with
    the secret as its durable-region contents, held by nobody. -/
theorem durableRun_stops :
    LeakFree durableStart (durableSetup ++ [.endCtx 0 0]) ∧
    Erasure (fun _ => false) durableStart (durableSetup ++ [.endCtx 0 0]) ∧
    (∃ cell, (durableStart.after (durableSetup ++ [.endCtx 0 0])).cells 1 = some cell ∧ cell.state = .live ∧
      cell.label = 1) ∧
    (durableStart.after (durableSetup ++ [.endCtx 0 0])).word 1 = 5 ∧
    (durableStart.after (durableSetup ++ [.endCtx 0 0])).held 0 = [] := by
  refine ⟨leakFree_of_all ?_, ?_, ⟨⟨1, 0, 0, 1, .data, 0, .live, secretLayout, false⟩, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine allSteps_step True.intro (allSteps_step True.intro (allSteps_step ⟨?_, ?_, ?_⟩ (allSteps_done _)))
    · rintro cap hc cell hcell - ⟨-, hd⟩ -
      have hcap : cap = secretCap := List.mem_singleton.mp (show cap ∈ [secretCap] from hc)
      subst hcap
      have hce : some (⟨1, 0, 0, 1, .data, 0, .live, secretLayout, false⟩ : Cell) = some cell := hcell
      cases hce
      exact hd rfl
    · intro l r hl
      cases hl
    · intro l
      rfl
  · exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _)))

/-- A free of the durable cell stays an erasure: freeing it with the secret in it is refused. -/
theorem durable_free_erases : ¬ Erasure (fun _ => false) durableStart (durableSetup ++ [.free 0 secretCap 0 0]) := by
  intro h
  have h1 := (h 2 (.free 0 secretCap 0 0) rfl).1 _ rfl rfl Nat.zero_lt_one 0 1 List.mem_cons_self (Nat.le_refl 1)
    (Nat.lt_succ_self 1)
  cases h1

/-- A context cannot leave its domain owing the durable cell. -/
theorem durable_switch_owes : ¬ LeakFree durableStart (durableSetup ++ [.switchDomain 0 1 0]) := fun h =>
  (h 2 (.switchDomain 0 1 0) rfl).1 secretCap (durableSetup_owes _) _ rfl rfl rfl rfl

end Gabbro.Core.Ref
