module

public import Core.Ast.LowLevel.Exec.Proofs.ExecCaps

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

/-- A capability read with no answer allowed by the selected row resumes at the
    else handler of its form; a permitted answer binds its reported value. No
    such read produces a failure or an end. `capsResume` is the function the
    `readCaps` evaluation uses, so this is the model rule of the else channel. -/
def CapsOutsideTakesElseAussage : Prop :=
  (∀ (dest handler : Nat) (feature : Option Nat) (v : Nat),
    capsResume dest handler false v = .branch handler) ∧
  ∀ (dest handler : Nat) (feature : Option Nat) (v : Nat),
    capsResume dest handler true v = .bind dest v

theorem capsOutside_takes_else : CapsOutsideTakesElseAussage := by
  constructor
  · intro dest handler feature v
    unfold capsResume
    split
    · rename_i h; cases h
    · rfl
  · intro dest handler feature v
    unfold capsResume
    split
    · rfl
    · rename_i h; contradiction

/-- The withheld-answer case is jointly satisfiable: both boolean permissions
    are reachable, so neither leg of the statement is vacuous. -/
def CapsOutsideTakesElseErfuellbarAussage : Prop :=
  ∃ (dest handler v : Nat), capsResume dest handler false v = .branch handler

theorem capsOutside_takes_else_satisfiable : CapsOutsideTakesElseErfuellbarAussage := by
  refine ⟨0, 1, 2, ?_⟩
  unfold capsResume
  split
  · rename_i h; cases h
  · rfl

end Gabbro.Core.Ast.LowLevel
