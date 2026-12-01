module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold

/-
  The invariant behind the handle guarantees of bridge B, and the steps that do not touch handles.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- The facts behind the handle guarantees: every handle of `Ref` is the full write handle; a held handle
    of a live cell is held in B; whatever B holds is held in `Ref` or its cell ended; a cell is live exactly
    when no event ended it; ends and gives are by the context that allocated the cell; and every use, grant
    and wrap target so far had its handle held, its cell allocated by its context before and not ended. -/
structure HoldInv (P : List Ev) (rd : Reader) : Prop where
  full : ∀ (c : Ctx) (cap : Cap), cap ∈ rd.state.held c → cap.rights = 0 ∧ cap.write = true
  held : ∀ (c : Ctx) (cap : Cap), cap ∈ rd.state.held c →
    (∃ cell, rd.state.cells cap.loc = some cell ∧ cell.state = .live ∧ cap.gen = cell.gen) →
    HH P c (toHandle cap) P.length
  back : ∀ (c : Ctx) (h : Handle), HH P c h P.length →
    (∃ cap ∈ rd.state.held c, cap.loc = h.base ∧ cap.gen = h.gen) ∨ (∃ f, f < P.length ∧ (XL P).Ends f h.base h.gen)
  live : ∀ (b : Loc) (cell : Cell), rd.state.cells b = some cell →
    (cell.state = .live ↔ NoEndBefore P b cell.gen P.length)
  endsBy : ∀ (f b gen : Nat), (XL P).Ends f b gen → ∃ e a sz, P[f]? = some e ∧ AllocAt P a e.ctx b sz
  givesBy : ∀ (c : Ctx) (h : Handle) (g : Nat), (XL P).Gives c h g → ∃ a sz, AllocAt P a c h.base sz
  uses : ∀ (i : Nat) (ev : Ev) (c : Ctx) (h : Handle), P[i]? = some ev →
    (ev.Uses c h ∨ ∃ d a, ev = .grant c d h a) →
    HH P c h i ∧ NoEndBefore P h.base h.gen i ∧
      ∃ a sz o l kd pu du, a < i ∧ P[a]? = some (Ev.alloc c h.base sz h.gen o l kd pu du)
  wraps : ∀ (i c : Nat) (key : Handle) (dest : Nat), P[i]? = some (Ev.wrap c key dest) →
    ∃ gen, NoEndBefore P dest gen i ∧ ∃ a sz o l kd pu du, a < i ∧ P[a]? = some (Ev.alloc c dest sz gen o l kd pu du)

/-- A step that touches no handle and no cell. -/
def Neutral (r : Step) : Prop :=
  (∀ c base size label kind purpose dur, r ≠ .alloc c base size label kind purpose dur) ∧
  (∀ c d cap a, r ≠ .grant c d cap a) ∧ (∀ c via rights, r ≠ .protect c via rights) ∧
  (∀ c via dur, r ≠ .free c via dur) ∧ (∀ c via, r ≠ .quarantine c via) ∧ (∀ c via, r ≠ .revoke c via) ∧
  (∀ c via, r ≠ .takeBack c via) ∧ (∀ c, r ≠ .endCtx c)

theorem neutral_held {s : State} {r : Step} (hn : Neutral r) : (Step.apply s r).held = s.held := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  cases r with
  | alloc c b sz l k p d => exact absurd rfl (h1 c b sz l k p d)
  | grant c d cap a => exact absurd rfl (h2 c d cap a)
  | protect c v r => exact absurd rfl (h3 c v r)
  | revoke c v => exact absurd rfl (h6 c v)
  | _ => rfl

theorem neutral_cells {s : State} {r : Step} (hn : Neutral r) : (Step.apply s r).cells = s.cells := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  cases r with
  | alloc c b sz l k p d => exact absurd rfl (h1 c b sz l k p d)
  | free c v d => exact absurd rfl (h4 c v d)
  | quarantine c v => exact absurd rfl (h5 c v)
  | revoke c v => exact absurd rfl (h6 c v)
  | takeBack c v => exact absurd rfl (h7 c v)
  | _ => rfl

/-- The event of a neutral step gives nothing, takes nothing and ends nothing. -/
theorem neutral_event {P : List Ev} {rd : Reader} {r : Step} (hn : Neutral r) :
    (∀ c h, ¬ (XL (P ++ [rd.event r])).Gives c h P.length) ∧
    (∀ c h, ¬ (XL (P ++ [rd.event r])).Loses c h P.length) ∧
    (∀ b gen, ¬ (XL (P ++ [rd.event r])).Ends P.length b gen) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  have hl : (P ++ [rd.event r])[P.length]? = some (rd.event r) := get_append_len
  refine ⟨?_, ?_, ?_⟩
  · intro c h hg
    rcases hg with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;>
      have he := Option.some.inj (hl.symm.trans hev) <;> cases r <;>
      first | exact h1 _ _ _ _ _ _ _ rfl | exact h2 _ _ _ _ rfl | exact h3 _ _ _ rfl | cases he
  · intro c h hlos
    rcases hlos with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;>
      have he := Option.some.inj (hl.symm.trans hev) <;> cases r <;>
      first | exact h2 _ _ _ _ rfl | exact h4 _ _ _ rfl | exact h5 _ _ rfl | exact h7 _ _ rfl |
        exact h6 _ _ rfl | exact h3 _ _ _ rfl | exact h8 _ rfl | cases he
  · intro b gen hend
    rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
      have he := Option.some.inj (hl.symm.trans hev) <;> cases r <;>
      first | exact h4 _ _ _ rfl | exact h5 _ _ rfl | exact h7 _ _ rfl | exact h6 _ _ rfl | cases he

end Gabbro.Core.Bridge
