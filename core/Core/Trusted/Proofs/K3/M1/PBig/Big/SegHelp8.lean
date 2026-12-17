module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Inv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  A status register of `p_big` takes the result of an allocation (`allocS` into register
  `8`, `allocP` into register `9`). Setting it keeps the invariant: no field of `PBigInv`
  reads a status register but the labels, which lie in `{0, 1 <<< 64}`, and the release
  flags, which `Ctl.set` clears; the failure facts at the new state are supplied by the
  caller, which knows the allocation outcome.
-/

/-- Setting register `9` of context `0` keeps the invariant, given the stored label lies
    in `{0, 1 <<< 64}` and the failure facts at the new state. -/
theorem pBigInv_set9 {R : State} {C : Ctx → Ctl} {U : Nat → Nat} {T : List (Ctx × Domain × Nat)} {lA : Ctl}
    {val lb : Nat} (hu : PBigInv ⟨R, upd C 0 lA, U, T⟩)
    (hlb : lb = 0 ∨ lb = 1 <<< 64)
    (hfail : PBigFailAt ((upd C 0 (lA.set 9 val lb) 0).pc)
      ⟨R, upd C 0 (lA.set 9 val lb), U, T⟩) :
    PBigInv ⟨R, upd C 0 (lA.set 9 val lb), U, T⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hlabs, hrel, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25, h26, h27, h28⟩ := hu
  refine ⟨h1, h2, ⟨h3.1, h3.2.1, ?_⟩, h4, h5, h6, h7, h8, h9, ?_, ⟨?_, hrel.2⟩, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, hfail⟩
  · intro c hc
    have hp := h3.2.2 c hc
    dsimp only at hp ⊢
    rw [updAtOther _ _ hc] at hp ⊢
    exact hp
  · intro c r
    by_cases hc : c = 0
    · subst hc
      have hl := hlabs 0 r
      dsimp only at hl ⊢
      rw [updAtSelf] at hl
      rw [updAtSelf]
      refine ⟨?_, hl.2.1, hl.2.2.1, hl.2.2.2⟩
      show upd lA.lab 9 lb r = 0 ∨ upd lA.lab 9 lb r = 1 <<< 64
      by_cases hr9 : r = 9
      · rw [hr9, updAtSelf]
        exact hlb
      · rw [updAtOther _ _ hr9]
        exact hl.1
    · have hl := hlabs c r
      dsimp only at hl ⊢
      rw [updAtOther _ _ hc] at hl
      rw [updAtOther _ _ hc]
      exact hl
  · intro c r hr6
    by_cases hc : c = 0
    · subst hc
      have hl := hrel.1 0 r hr6
      dsimp only at hl ⊢
      rw [updAtSelf] at hl
      rw [updAtSelf]
      show upd lA.rel 9 false r = false
      by_cases hr9 : r = 9
      · rw [hr9, updAtSelf]
      · rw [updAtOther _ _ hr9]
        exact hl
    · have hl := hrel.1 c r hr6
      dsimp only at hl ⊢
      rw [updAtOther _ _ hc] at hl
      rw [updAtOther _ _ hc]
      exact hl

/-- Setting register `8` of context `0` keeps the invariant, given the stored label lies
    in `{0, 1 <<< 64}` and the failure facts at the new state. -/
theorem pBigInv_set8 {R : State} {C : Ctx → Ctl} {U : Nat → Nat} {T : List (Ctx × Domain × Nat)} {lA : Ctl}
    {val lb : Nat} (hu : PBigInv ⟨R, upd C 0 lA, U, T⟩)
    (hlb : lb = 0 ∨ lb = 1 <<< 64)
    (hfail : PBigFailAt ((upd C 0 (lA.set 8 val lb) 0).pc)
      ⟨R, upd C 0 (lA.set 8 val lb), U, T⟩)
    (hcont : ((pBigBase + 9 ≤ (lA.set 8 val lb).pc ∧ (lA.set 8 val lb).pc ≤ pBigBase + 14) ∧
      (lA.set 8 val lb).reg 8 = 1 → R.word ((lA.set 8 val lb).cap 2).loc = 0)) :
    PBigInv ⟨R, upd C 0 (lA.set 8 val lb), U, T⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hlabs, hrel, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23, h24, h25, h26, h27, h28⟩ := hu
  refine ⟨h1, h2, ⟨h3.1, h3.2.1, ?_⟩, h4, h5, h6, h7, h8, h9, ?_, ⟨?_, hrel.2⟩, h12, h13, h14, h15,
    ⟨h16.1, hcont⟩, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, hfail⟩
  · intro c hc
    have hp := h3.2.2 c hc
    dsimp only at hp ⊢
    rw [updAtOther _ _ hc] at hp ⊢
    exact hp
  · intro c r
    by_cases hc : c = 0
    · subst hc
      have hl := hlabs 0 r
      dsimp only at hl ⊢
      rw [updAtSelf] at hl
      rw [updAtSelf]
      refine ⟨?_, hl.2.1, hl.2.2.1, hl.2.2.2⟩
      show upd lA.lab 8 lb r = 0 ∨ upd lA.lab 8 lb r = 1 <<< 64
      by_cases hr8 : r = 8
      · rw [hr8, updAtSelf]
        exact hlb
      · rw [updAtOther _ _ hr8]
        exact hl.1
    · have hl := hlabs c r
      dsimp only at hl ⊢
      rw [updAtOther _ _ hc] at hl
      rw [updAtOther _ _ hc]
      exact hl
  · intro c r hr6
    by_cases hc : c = 0
    · subst hc
      have hl := hrel.1 0 r hr6
      dsimp only at hl ⊢
      rw [updAtSelf] at hl
      rw [updAtSelf]
      show upd lA.rel 8 false r = false
      by_cases hr8 : r = 8
      · rw [hr8, updAtSelf]
      · rw [updAtOther _ _ hr8]
        exact hl
    · have hl := hrel.1 c r hr6
      dsimp only at hl ⊢
      rw [updAtOther _ _ hc] at hl
      rw [updAtOther _ _ hc]
      exact hl

end Gabbro.Core.Goal.M1
