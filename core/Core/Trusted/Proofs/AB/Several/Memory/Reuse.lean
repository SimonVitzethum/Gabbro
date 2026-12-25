module

public import Core.Trusted.Proofs.AB.Several.Memory.Life
public import Core.Trusted.Proofs.Ref.RaceSteps

/-
  Memory that is used again: in a memory safe run of A without a race the steps that concern one word are ordered as
  they come, where one of them changes it (`ordered`). An allocation zeroes the word; it comes after the free of the
  cell that covered the word before, the free after every use of that cell, every use of the new cell after its
  allocation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The step reads or writes the word `l`, or makes a cell that covers it. -/
def _root_.Gabbro.Core.Ref.Step.On (l : Nat) : Step → Prop
  | .access _ _ ev _ _ => ev.loc = l
  | .alloc _ b m .. => b ≤ l ∧ l < b + m
  | _ => False

/-- The step changes the word `l`: it writes it, or zeroes it with a new cell. -/
def _root_.Gabbro.Core.Ref.Step.Alters (l : Nat) : Step → Prop
  | .access _ _ ev _ _ => ev.loc = l ∧ ev.kind.writes = true
  | .alloc _ b m .. => b ≤ l ∧ l < b + m
  | _ => False

/-- The step is a plain access or makes a cell. -/
def _root_.Gabbro.Core.Ref.Step.Sharp : Step → Prop
  | .access _ _ ev _ _ => ev.order = .na
  | .alloc .. => True
  | _ => False

variable {s₀ : State} {run : Run} {i j n b m l : Nat} {cell : Cell} {st st' : Step}

section Safe

variable (hT : ∀ (i : Nat) (st : Step), run[i]? = some st → st.tracked = true)
  (hS : MemorySafe s₀ run) (h0 : Fallow s₀)
include hT hS h0

/-- Who frees a cell can use it: nothing is revoked here. -/
theorem free_usable {c d shp : Nat} {v : Cap} (h : run[n]? = some (.free c v d shp)) :
    Usable (Before s₀ run n) c v := by
  rcases hS n _ h with h1 | ⟨-, h1, -⟩
  · exact h1.1
  · rw [show (s₀.after (run.take n)).revoked = [] from
      revoked_none hT h0.revoked n (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1)] at h1
    cases h1

/-- A new cell over a live one comes after the free of that one. -/
theorem over {c b' m' lb p d shp : Nat} {k : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (h : (Before s₀ run i).cells b = some cell) (hl : cell.state = .live) (h1 : b ≤ l) (h2 : l < b + cell.size)
    (hj : run[j]? = some (.alloc c b' m' lb k p d ly ex shp)) (h3 : b' ≤ l) (h4 : l < b' + m') (hij : i ≤ j) :
    ∃ f c v d shp, i ≤ f ∧ f < j ∧ run[f]? = some (.free c v d shp) ∧ v.loc = b ∧
      (Before s₀ run f).cells b = some cell ∧ StepHb run f j := by
  have hn := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1
  rcases ends hT hS h hl j hij hn with h5 | ⟨f, st, h5, h6, h7, ⟨c', v, d', shp', rfl, h8⟩, h9⟩
  · rcases (hS j _ hj).1 b cell h5 (by rw [hl]; exact nofun) with h6 | h6
    · exact absurd (Nat.lt_of_lt_of_le h2 h6) (Nat.not_lt.mpr h3)
    · exact absurd (Nat.lt_of_lt_of_le h4 h6) (Nat.not_lt.mpr h1)
  · subst h8
    obtain ⟨a, ⟨h10, h11, h12⟩, -⟩ := life hT h0.cells f (Nat.le_trans (Nat.le_of_lt h6) hn) cell h9 hl
    refine ⟨f, c', v, d', shp', h5, h6, h7, rfl, h9, .sync ⟨h6, ?_⟩⟩
    iterate 6 (apply Or.inr)
    exact .inl ⟨c', v, d', shp', b', m', a, cell.size, h7, by rw [hj]; rfl, h10, h11, h12,
      Nat.lt_of_le_of_lt h3 h2, Nat.lt_of_le_of_lt h1 h4⟩

/-- A cell is freed after it was made. -/
theorem free_after {c d shp : Nat} {v : Cap} (h : run[n]? = some (.free c v d shp))
    (h1 : (Before s₀ run n).cells v.loc = some cell) : ∃ a, MadeAt run a n v.loc cell.size ∧ StepHb run a n := by
  obtain ⟨a, h2, h3, -⟩ := first hT hS h0 h rfl rfl (free_usable hT hS h0 h) h1
  exact ⟨a, h2, h3⟩

/-- An allocation leaves a live cell of its size. -/
theorem fresh_cell {c b m lb p d shp : Nat} {k : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool}
    (h : run[n]? = some (.alloc c b m lb k p d ly ex shp)) :
    ∃ cell, (Before s₀ run (n + 1)).cells b = some cell ∧ cell.state = .live ∧ cell.size = m := by
  rcases cells_step (hT n _ h) (Before s₀ run n) b with ⟨m', c₁, h1, h2, h3, h4, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩
  · cases h1
    exact ⟨c₁, by rw [before_succ h]; exact h2, h4, h3⟩
  · cases h1
  · exact absurd rfl (h1 m)

variable (hR : ∀ i j, ¬ StepRace s₀ run i j)
include hR

/-- A cell is freed after every use of it. -/
theorem used_before {c c' d d' shp : Nat} {v v' : Cap} {ev : Event} {au : Option Msg}
    (h : run[i]? = some (.access c v ev au d)) (hj : run[j]? = some (.free c' v' d' shp)) (hij : i < j)
    (h1 : (Before s₀ run i).cells v.loc = some cell) (h2 : v'.loc = v.loc)
    (h3 : (Before s₀ run j).cells v.loc = some cell) : StepHb run i j := by
  obtain ⟨-, c₁, h4, -, h5⟩ := (hS i _ h).1
  obtain ⟨-, c₂, h6, -, h7⟩ := free_usable hT hS h0 hj
  cases h1.symm.trans h4
  rw [h2] at h6
  cases h3.symm.trans h6
  refine Classical.byContradiction fun hn => hR i j (.inr (.inl ⟨v, v', ?_, ?_, h2.symm, h5.trans h7.symm, hij, hn⟩))
  · rw [h]; rfl
  · rw [hj]; rfl

/-- The steps that concern one word are ordered as they come, where one of them changes it and one is sharp. -/
theorem ordered (hN : ∀ (i : Nat) c v ev au d, run[i]? = some (.access c v ev au d) →
    ev.ctx = c ∧ ev.part = {}) (hij : i < j)
    (hi : run[i]? = some st) (hj : run[j]? = some st') (h1 : st.On l) (h2 : st'.On l)
    (hs : st.Sharp ∨ st'.Sharp) (h3 : st.Alters l ∨ st'.Alters l) : StepHb run i j := by
  have hn := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1
  cases st with
  | access c v ev au d =>
    obtain ⟨hu, -, cell, h4, h5, h6, -⟩ := hS i _ hi
    replace h1 : ev.loc = l := h1
    subst h1
    have hl : cell.state = .live := by
      obtain ⟨-, c₁, h7, h8, -⟩ := hu
      cases h4.symm.trans h7
      exact h8
    cases st' with
    | access c' v' ev' au' d' =>
      by_cases hc : c = c'
      · exact .po hij hi hj hc rfl rfl
      · have plain : ∀ {o : Order}, o = .na → o.atomic = false := fun h => by rw [h]; rfl
        refine Classical.byContradiction fun hn => hR i j (.inl ⟨_, _, _, _, _, _, _, _, _, _, hi, hj,
          ⟨h2.symm, fun h => hc ?_, h3.imp And.right And.right, ?_⟩, hs.imp plain fun h => .inl (plain h), hn, fun h =>
              ?_⟩)
        · rw [← (hN i _ _ _ _ _ hi).1, h, (hN j _ _ _ _ _ hj).1]
        · rw [(hN i _ _ _ _ _ hi).2, (hN j _ _ _ _ _ hj).2]; rfl
        · exact absurd (stepHb_lt h) (Nat.not_lt.mpr (Nat.le_of_lt hij))
    | alloc =>
      obtain ⟨f, c₁, v₁, d₁, shp₁, h7, h8, h9, h10, h11, h12⟩ :=
          over hT hS h0 h4 hl h5 h6 hj h2.1 h2.2 (Nat.le_of_lt hij)
      have h13 : i < f := by
        rcases Nat.lt_or_eq_of_le h7 with h13 | rfl
        · exact h13
        · cases hi.symm.trans h9
      exact .trans (used_before hT hS h0 hR hi h9 h13 h4 h10 h11) h12
    | _ => exact h2.elim
  | alloc c b m lb k p d ly ex shp =>
    obtain ⟨cell, h4, hl, hz⟩ := fresh_cell hT hS h0 hi
    have h6 : l < b + cell.size := by rw [hz]; exact h1.2
    -- a later cell over the word was made after this one was freed
    have again : ∀ a c b m lb k p d ly ex shp, i < a → run[a]? = some (.alloc c b m lb k p d ly ex shp) → b ≤ l →
        l < b + m → StepHb run i a := by
      intro a c' b' m' lb' k' p' d' ly' ex' shp' h7 h8 h9 h10
      obtain ⟨f, c₁, v₁, d₁, shp₁, h11, h12, h13, rfl, h14, h15⟩ := over hT hS h0 h4 hl h1.1 h6 h8 h9 h10 h7
      obtain ⟨a', ⟨h16, h17, h18⟩, h19⟩ := free_after hT hS h0 h13 h14
      have h20 : a' = i := by
        have h21 : (run[i]?).bind Step.allocExtent = some (v₁.loc, m) := by rw [hi]; rfl
        rcases Nat.lt_trichotomy a' i with h20 | h20 | h20
        · exact absurd h21 (h18 i h20 h11 m)
        · exact h20
        · -- the cell of step `i` would not be there any more
          obtain ⟨c₂, h22, -, h23⟩ := gen_up hT h4 f h11 (Nat.le_trans (Nat.le_of_lt h12)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h8).1))
          cases h14.symm.trans h22
          exact absurd (h23 a' _ h20 h16 h17) (Nat.lt_irrefl _)
      subst h20
      exact .trans h19 h15
    cases st' with
    | access c' v ev au d' =>
      obtain ⟨hu, -, c₁, h7, h8, h9, -⟩ := hS j _ hj
      replace h2 : ev.loc = l := h2
      subst h2
      obtain ⟨a, h10, h11, h12⟩ := first hT hS h0 hj rfl rfl hu h7
      have hl' : c₁.state = .live := by
        obtain ⟨-, c₂, h13, h14, -⟩ := hu
        cases h7.symm.trans h13
        exact h14
      rcases Nat.lt_trichotomy i a with h13 | rfl | h13
      · have h14 := h10.2.1
        cases h15 : run[a]? with
        | none => rw [h15] at h14; cases h14
        | some q =>
          rw [h15] at h14
          cases q with
          | alloc =>
            cases h14
            exact .trans (again a _ _ _ _ _ _ _ _ _ _ h13 h15 h8 h9) h11
          | allocFresh => cases hT a _ h15
          | _ => cases h14
      · exact h11
      · -- the cell used stood here before
        rcases (hS i _ hi).1 _ c₁ (h12 i h13 (Nat.le_of_lt hij)) (by rw [hl']; exact nofun) with h14 | h14
        · exact absurd (Nat.lt_of_lt_of_le h9 h14) (Nat.not_lt.mpr h1.1)
        · exact absurd (Nat.lt_of_lt_of_le h1.2 h14) (Nat.not_lt.mpr h8)
    | alloc => exact again j _ _ _ _ _ _ _ _ _ _ hij hj h2.1 h2.2
    | _ => exact h2.elim
  | _ => exact h1.elim

end Safe

end Gabbro.Core.Axiomatic
