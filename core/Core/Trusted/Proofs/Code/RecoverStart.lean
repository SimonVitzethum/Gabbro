module

public import Core.Trusted.Goal.Legs2

@[expose] public section

/-
  The recovery invariant of a free start (`Decl.recoverFrom`): from durable contents that satisfy the invariant the
  guarantees are the ones over the declarations themselves, and from contents that violate it only the invariant
  itself is no longer owed, never another guarantee.
-/

namespace Gabbro.Core.Ref

/-- From contents that satisfy the invariant the declarations are unchanged. -/
theorem Decl.recoverFrom_of_recover {d : Decl} {img : Nat → Nat} (h : d.recover img = true) :
    d.recoverFrom img = d := by
  unfold Decl.recoverFrom
  simp only [h, Bool.not_true, Bool.false_or]

/-- From contents that violate the invariant every crash image is allowed, and nothing else changes. -/
theorem Decl.recoverFrom_of_not {d : Decl} {img : Nat → Nat} (h : d.recover img = false) :
    d.recoverFrom img = { d with recover := fun _ => true } := by
  unfold Decl.recoverFrom
  simp only [h, Bool.not_false, Bool.true_or]

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- On B the leg of a free start that satisfies the invariant is the leg over the declarations themselves. -/
theorem bGuaranteesFrom_eq (M : CodeModel) (p : String) (hw : Hw) (x : Execution) {img : Nat → Nat}
    (h : (M.decl p).recover img = true) :
    M.BGuaranteesOf p ((M.decl p).recoverFrom img) hw x = M.BGuarantees p hw x := by
  rw [Decl.recoverFrom_of_recover h]
  rfl

/-- On A the leg of a free start that satisfies the invariant reads the declarations themselves. -/
theorem runGuaranteesFrom_eq (M : CodeModel) (p : String) (hw : Hw) (s : State) (es : List (Option CEv))
    (h : (M.decl p).recover s.durable = true) :
    M.AGuaranteesFrom p hw s es → RunGuarantees (M.decl p) s (emitted CEv.emit es) hw := by
  intro hg
  have hr := hg.1
  rw [Decl.recoverFrom_of_recover h] at hr
  exact hr

end Gabbro.Core.Goal
