module

public import Core.Trusted.Axiomatic.Thread.Exec

/-
  Who gives a handle on machine B: the creation of its cell, a grant, a share, or the exit of a context forced out
  (`Execution.Gives.givesTo`, `heldList_from`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution}

/-- The event at `a` creates the cell `(base, gen)` of `size` words for context `c`. -/
def Execution.Makes (x : Execution) (c a base size gen : Nat) : Prop :=
  (∃ owner label kind purpose dur ly shp,
    x.event a = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
  ∃ owner label kind purpose dur ly shp content,
    x.event a = some (.allocFresh c base size gen owner label kind purpose dur ly shp content)

/-- Some event creates the cell of the handle `h` with extent `size` at `b`. -/
def Execution.Extent (x : Execution) (b : Nat) (h : Handle) (size : Nat) : Prop :=
  ∃ owner label kind purpose, x.Created b h.base size h.gen owner label kind purpose

theorem Execution.Makes.created {c a base size gen : Nat} (h : x.Makes c a base size gen) :
    ∃ owner label kind purpose, x.Created a base size gen owner label kind purpose := by
  rcases h with ⟨o, l, k, p, d, y, s, h⟩ | ⟨o, l, k, p, d, y, s, n, h⟩
  · exact ⟨o, l, k, p, Or.inl ⟨c, d, y, s, h⟩⟩
  · exact ⟨o, l, k, p, Or.inr ⟨c, d, y, s, n, h⟩⟩

/-- The event passes a handle of the cell at `base` on, as `sharedIn` reads it. -/
def Ev.passesOn (base : Nat) : Ev → Bool
  | .share _ _ h _ => h.base == base
  | .grant _ _ h _ _ => h.base == base
  | .preempt _ _ hs _ => hs.any fun h => h.base == base
  | _ => false

/-- The event of context `c`, or that ends it, which everybody may see: it creates, ends or passes on a cell, or forces
    `c` out, or is a crash. -/
def Ev.loud (c : Ctx) : Ev → Bool
  | .alloc c' .. | .allocFresh c' .. | .free c' .. | .quarantine c' .. | .revoke c' .. | .grant c' .. | .share c' ..
    | .preempt _ c' .. => c' == c
  | .crash | .crashWarm => true
  | _ => false

/-- Event `p` shows a step of `c` or its end. -/
def Execution.Loud (x : Execution) (c p : Nat) : Prop := ∃ e, x.event p = some e ∧ e.loud c = true

/-- The event gives context `c` a handle of the cell of `h`. -/
def Ev.givesTo (c : Ctx) (h : Handle) : Ev → Prop
  | .alloc c' b _ g .. | .allocFresh c' b _ g .. => c' = c ∧ b = h.base ∧ g = h.gen
  | .grant _ d h' .. => d = c ∧ h'.base = h.base ∧ h'.gen = h.gen
  | .share _ d h' _ => d = c ∧ h'.base = h.base ∧ h'.gen = h.gen
  | .preempt c' _ hs _ => c' = c ∧ ∃ h' ∈ hs, h'.base = h.base ∧ h'.gen = h.gen
  | _ => False

theorem Execution.Gives.givesTo {c : Ctx} {h : Handle} {s : Nat} (hg : x.Gives c h s) :
    ∃ e, x.event s = some e ∧
      (e.givesTo c h ∨ ∃ h0 shp, e = .protect c h0 shp ∧ h0.base = h.base ∧ h0.gen = h.gen) := by
  rcases hg with ⟨sz, o, l, k, p, d, y, sh, he, -⟩ | ⟨sz, o, l, k, p, d, y, sh, n, he, -⟩ | ⟨d, a, sh, he⟩ |
    ⟨d, sh, he⟩ | ⟨h0, sh, he, h1, h2, -⟩ | ⟨c', hs, sh, he, -, h1⟩
  · exact ⟨_, he, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, he, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, he, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, he, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, he, Or.inr ⟨h0, sh, rfl, h1, h2⟩⟩
  · exact ⟨_, he, Or.inl ⟨rfl, h, h1, rfl, rfl⟩⟩

/-- One event takes the list of held handles of `c` one step further. -/
theorem heldList_succ (x : Execution) (c : Ctx) (n : Nat) : ∃ own, x.heldList c (n + 1) =
    (x.event n).elim (x.heldList c n) (heldStep c own (x.heldList c n)) := by
  unfold Execution.heldList
  rw [List.range_succ, List.filterMap_append, List.foldl_append]
  cases h : x.event n with
  | none => exact ⟨[0], by rw [List.filterMap_cons_none h]; rfl⟩
  | some e => exact ⟨_, by rw [List.filterMap_cons_some h]; rfl⟩

theorem heldStep_from {c : Ctx} {own : List Ctx} {hs : List Handle} {e : Ev} {h : Handle}
    (hm : h ∈ heldStep c own hs e) : (∃ h' ∈ hs, h'.base = h.base ∧ h'.gen = h.gen) ∨ e.givesTo c h := by
  have old : ∀ {h}, h ∈ hs → ∃ h' ∈ hs, h'.base = h.base ∧ h'.gen = h.gen := fun h1 => ⟨_, h1, rfl, rfl⟩
  have passed : ∀ {c' d : Ctx} {h1 : Handle} {b : Prop}, h ∈ (if d = c then if c' ∈ own then h1 :: hs else hs ++ [h1]
      else if c' = c then hs.filter fun h' => h' ≠ h1 else hs) → (∃ h' ∈ hs, h'.base = h.base ∧ h'.gen = h.gen) ∨
        (d = c ∧ h1.base = h.base ∧ h1.gen = h.gen) := by
    intro c' d h1 _ hm
    split at hm
    · split at hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inr ⟨by assumption, rfl, rfl⟩
        · exact Or.inl (old hm)
      · rcases List.mem_append.mp hm with hm | hm
        · exact Or.inl (old hm)
        · cases List.mem_singleton.mp hm
          exact Or.inr ⟨by assumption, rfl, rfl⟩
    · split at hm
      · exact Or.inl (old (List.mem_filter.mp hm).1)
      · exact Or.inl (old hm)
  cases e with
  | alloc c' b s g o l k p d y sh =>
      change h ∈ (if c' = c then _ else _) at hm
      split at hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inr ⟨by assumption, rfl, rfl⟩
        · exact Or.inl (old hm)
      · exact Or.inl (old hm)
  | allocFresh c' b s g o l k p d y sh n =>
      change h ∈ (if c' = c then _ else _) at hm
      split at hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inr ⟨by assumption, rfl, rfl⟩
        · exact Or.inl (old hm)
      · exact Or.inl (old hm)
  | grant c' d h1 a sh => exact passed (b := True) hm
  | share c' d h1 sh =>
      change h ∈ (if d = c then if c' ∈ own then h1 :: hs else hs ++ [h1] else hs) at hm
      split at hm
      · split at hm
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact Or.inr ⟨by assumption, rfl, rfl⟩
          · exact Or.inl (old hm)
        · rcases List.mem_append.mp hm with hm | hm
          · exact Or.inl (old hm)
          · cases List.mem_singleton.mp hm
            exact Or.inr ⟨by assumption, rfl, rfl⟩
      · exact Or.inl (old hm)
  | protect c' h1 sh =>
      change h ∈ (if c' = c then hs.map fun h' => if h'.base = h1.base ∧ h'.gen = h1.gen then { h' with write := false }
        else h' else hs) at hm
      split at hm
      · obtain ⟨h', h2, h3⟩ := List.mem_map.mp hm
        refine Or.inl ⟨h', h2, ?_⟩
        rw [← h3]
        split <;> exact ⟨rfl, rfl⟩
      · exact Or.inl (old hm)
  | preempt c' d hs' sh =>
      change h ∈ (if d = c then [] else if c' = c then hs' ++ hs else hs) at hm
      split at hm
      · cases hm
      · split at hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact Or.inr ⟨by assumption, h, hm, rfl, rfl⟩
          · exact Or.inl (old hm)
        · exact Or.inl (old hm)
  | crash => cases hm
  | crashWarm => cases hm
  | resetDev c' =>
      change h ∈ (if c' = c then [] else hs) at hm
      split at hm
      · cases hm
      · exact Or.inl (old hm)
  | endCtx c' sh =>
      change h ∈ (if c' = c then [] else hs) at hm
      split at hm
      · cases hm
      · exact Or.inl (old hm)
  | switchDomain c' d sh =>
      change h ∈ (if c' = c then [] else hs) at hm
      split at hm
      · cases hm
      · exact Or.inl (old hm)
  | free c' h1 d sh =>
      change h ∈ (if c' = c then hs.filter _ else hs) at hm
      split at hm
      · exact Or.inl (old (List.mem_filter.mp hm).1)
      · exact Or.inl (old hm)
  | quarantine c' h1 sh =>
      change h ∈ (if c' = c then hs.filter _ else hs) at hm
      split at hm
      · exact Or.inl (old (List.mem_filter.mp hm).1)
      · exact Or.inl (old hm)
  | revoke c' h1 sh =>
      change h ∈ (if c' = c then hs.filter _ else hs) at hm
      split at hm
      · exact Or.inl (old (List.mem_filter.mp hm).1)
      · exact Or.inl (old hm)
  | _ => exact Or.inl (old hm)

/-- A handle in the list `c` holds before event `n` was given by an earlier event. -/
theorem heldList_from {c : Ctx} {n : Nat} {h : Handle} (hm : h ∈ x.heldList c n) :
    ∃ m e h', m < n ∧ x.event m = some e ∧ e.givesTo c h' ∧ h'.base = h.base ∧ h'.gen = h.gen := by
  induction n generalizing h with
  | zero => cases hm
  | succ n ih =>
      obtain ⟨own, h1⟩ := heldList_succ x c n
      rw [h1] at hm
      cases he : x.event n with
      | none =>
          rw [he] at hm
          obtain ⟨m, e, h', h2, h3⟩ := ih hm
          exact ⟨m, e, h', Nat.lt_succ_of_lt h2, h3⟩
      | some e =>
          rw [he] at hm
          rcases heldStep_from hm with ⟨h', h2, h3, h4⟩ | h2
          · obtain ⟨m, e, h'', h5, h6, h7, h8, h9⟩ := ih h2
            exact ⟨m, e, h'', Nat.lt_succ_of_lt h5, h6, h7, h8.trans h3, h9.trans h4⟩
          · exact ⟨n, e, h, Nat.lt_succ_self n, he, h2, rfl, rfl⟩

end Gabbro.Core.Axiomatic
