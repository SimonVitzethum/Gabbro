module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Refuted.ListA2
public import Core.Trusted.Proofs.Ref.Independent.Tools
public import Core.Trusted.Proofs.Goal.Lengths

/-
  Every leg of machine A that does not hold by construction is broken by a run of a refused text (`brokenA_all`): the
  race of a plain store with an outside party, and the runs of the other legs together.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- An outside party beside the context. -/
def raceHead : List DeclLine := [.budget 0 0, .outside 1 0, .row 32]

/-- The write of the outside party. -/
def raceEvent : Event :=
  { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1, ty := 0 }

/-- A cell shared with the outside party `1`, which then writes it, and the instruction `s` on it. -/
def openText (s : Stmt) : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 0 0 0 false,
  .share (.num 0) (.num 1), s, .stop]

/-- The write of the outside party through the shared handle. -/
def openStep : Step := .access 1 ⟨0, 0, true⟩ raceEvent none 0

theorem brokenA_10 : BrokenA 10 :=
  brokenA raceHead (openText (.store (.num 0) (.num 3) (.num 3) .na 0 1 none)) false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.const ..) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl)) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.share ..) <|
      .cons _ (.env (r := openStep)
        ⟨by unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl, fun _ => rfl,
          fun _ => open_reach rfl rfl rfl rfl nofun rfl rfl rfl (by omega) rfl rfl rfl,
          rfl, .inl rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
          rfl, rfl, Nat.two_pow_pos 64, nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.store ..) (.refl _), fun h => by
        refine h.1 8 9 (.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, ⟨rfl, nofun, .inl rfl, rfl⟩, .inr (.inl rfl), ?_,
          fun h1 => absurd (stepHb_lt h1) (by omega)⟩)
        exact not_stepHb_next rfl rfl nofun
          (not_stepSync_access rfl rfl ⟨nofun, nofun⟩ (fun _ _ _ => nofun) fun _ _ _ => nofun)⟩

/-- Every leg of machine A that does not hold by construction is broken by a run of a refused text. -/
theorem brokenA_all : ∀ j, j < (stage.AList "" hwZero []).length → j ∉ aBuiltIn → BrokenA j := by
  intro j hj hn
  have hj : j < 33 := hj
  match j, hj with
  | 0, _ => exact brokenA_0
  | 1, _ => exact brokenA_1
  | 2, _ => exact brokenA_2
  | 3, _ => exact brokenA_3
  | 4, _ => exact brokenA_4
  | 5, _ => exact brokenA_5
  | 6, _ => exact brokenA_6
  | 7, _ => exact brokenA_7
  | 8, _ => exact brokenA_8
  | 10, _ => exact brokenA_10
  | 11, _ => exact brokenA_11
  | 12, _ => exact brokenA_12
  | 13, _ => exact brokenA_13
  | 14, _ => exact brokenA_14
  | 15, _ => exact brokenA_15
  | 16, _ => exact brokenA_16
  | 18, _ => exact brokenA_18
  | 21, _ => exact brokenA_21
  | 22, _ => exact brokenA_22
  | 23, _ => exact brokenA_23
  | 24, _ => exact brokenA_24
  | 25, _ => exact brokenA_25
  | 27, _ => exact brokenA_27
  | 28, _ => exact brokenA_28
  | 29, _ => exact brokenA_29
  | 30, _ => exact brokenA_30
  | 31, _ => exact brokenA_31
  | 32, _ => exact brokenA_32
  | 9, _ => exact absurd (.head _) hn
  | 17, _ => exact absurd (.tail _ (.head _)) hn
  | 19, _ => exact absurd (.tail _ (.tail _ (.head _))) hn
  | 20, _ => exact absurd (.tail _ (.tail _ (.tail _ (.head _)))) hn
  | 26, _ => exact absurd (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hn
  | n + 33, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left _ _))

end Gabbro.Core.Lang.M0a
