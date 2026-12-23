module

public import Core.Trusted.Proofs.AB.Several.Goal
public import Core.Trusted.Goal.Legs2

/-
  What the serialisation asks of the hardware where there are outside parties holds on the hardware of an accepted text:
  the goal makes such a text select row 21, and every hardware a text runs on has pages.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- `Pages` is no premise of its own for a text: `h` is the clause of the goal about texts with a device or an outside
    party. -/
theorem pages_of_text {M : CodeModel} {p : String} {hw : Hw} (hr : M.rowsHold p hw)
    (h : (devicesOfText p ≠ [] ∨ ∃ c, (M.decl p).outside c = true) →
      9 ∈ M.rowsOf p ∧ 13 ∈ M.rowsOf p ∧ 21 ∈ M.rowsOf p ∧ 22 ∈ M.rowsOf p ∧ 30 ∈ M.rowsOf p) :
    Pages (M.decl p) hw := fun c hc => by
  obtain ⟨k, -, h1⟩ := hr.2.1.1
  exact ⟨hr.1 21 (h (.inr ⟨c, hc⟩)).2.2.1, h1 ▸ Nat.ne_of_gt (Nat.two_pow_pos k)⟩

end Gabbro.Core.Axiomatic
