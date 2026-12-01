module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold6

/-
  `HoldInv` across a free, a quarantine, a take-back and a revoke.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

/-- An event that ends the cell of `toHandle via` for context `c` gives nothing, takes only that handle of
    `c`, and ends exactly that cell. -/
theorem endEvent_props {P : List Ev} {e : Ev} {c : Ctx} {via : Cap}
    (he : (∃ dur, e = Ev.free c (toHandle via) dur) ∨ e = Ev.quarantine c (toHandle via) ∨
      e = Ev.takeBack c (toHandle via) ∨ e = Ev.revoke c (toHandle via)) :
    (∀ x h, ¬ (XL (P ++ [e])).Gives x h P.length) ∧
    (∀ x h, (XL (P ++ [e])).Loses x h P.length → x = c ∧ h = toHandle via) ∧
    (∀ b gen, (XL (P ++ [e])).Ends P.length b gen ↔ b = via.loc ∧ gen = via.gen) := by
  have hP : (P ++ [e])[P.length]? = some e := get_append_len
  refine ⟨?_, ?_, ?_⟩
  · intro x h hg
    rcases hg with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;>
      rcases he with ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases hx
  · intro x h hl
    rcases hl with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;>
      rcases he with ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      cases hx <;> exact ⟨rfl, rfl⟩
  · intro b gen
    constructor
    · intro hend
      rcases hend with ⟨_, h', _, hev, hb, hg⟩ | ⟨_, h', hev, hb, hg⟩ | ⟨_, h', hev, hb, hg⟩ | ⟨_, h', hev, hb, hg⟩ <;>
        have hx := Option.some.inj (hP.symm.trans hev) <;>
        rcases he with ⟨_, rfl⟩ | rfl | rfl | rfl <;>
        cases hx <;> exact ⟨hb.symm, hg.symm⟩
    · rintro ⟨rfl, rfl⟩
      rcases he with ⟨dur, rfl⟩ | rfl | rfl | rfl
      · exact Or.inl ⟨c, _, dur, hP, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c, _, hP, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c, _, hP, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, _, hP, rfl, rfl⟩))

end Gabbro.Core.Bridge
