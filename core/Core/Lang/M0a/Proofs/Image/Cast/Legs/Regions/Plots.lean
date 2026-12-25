module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Housed
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Shelf
public import Core.Lang.M0a.Proofs.Image.Regions.Spaces

/-
  The regions a thread of a program can have (`Cast.Owns`): the private memory of its context, the places of the locks
  for context 0, and its rooms. Those of any two threads have no common word (`Cast.Estate.off`). And which of them are
  made at a line and not ended (`Cast.Hand`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- Where the memory of the contexts lies: that which a context marks as its own begins behind the words of the locks,
    ends before the rooms, and is apart from that of each other one. The locks of the image are those of the program. -/
structure Cast.Plots (Z : Cast) (locks : List (Nat × Nat × Nat)) : Prop where
  first : ∀ x, Z.Has x → ∀ c, Z.mem c → Z.latch x < (Z.img c).base
  under : ∀ c, Z.mem c → (Z.img c).base + (Z.img c).marked ≤ Z.top
  split : ∀ c d, Z.mem c → Z.mem d → c ≠ d → (Z.img c).base + (Z.img c).marked ≤ (Z.img d).base ∨
    (Z.img d).base + (Z.img d).marked ≤ (Z.img c).base
  pair : ∀ l ∈ Z.locks, Z.latch (.turn l) = Z.latch (.next l) + 1
  locks : ∀ q ∈ locks, ∃ l ∈ Z.locks, q.2.1 = 8 * Z.latch (.next l) ∧ q.2.2 = 16

/-- What the lines of the contexts do with the places of the locks: only context `0` makes and ends them, and it ends
    them all; the others look them up and give them back. -/
structure Cast.Racked (Z : Cast) : Prop where
  room : ∀ {c t a s w S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.allocS a s w) S → (Z.img c).cell a = none
  names : ∀ {c t a l S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t a S → (Z.img c).cell l ≠ none → S.arr l ≠ none →
    S.key l = true
  free : ∀ {c t a S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.free a) S → S.key a = true → c = 0
  place : ∀ {c t a s w l m n on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.allocL a s w l m n) on) S → c = 0
  bare : ∀ {t a S}, Spot (Z.regs 0) (Z.tree 0) t a S → S.given = []
  grant : ∀ {c t a x on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.grant a x) on) S → c ≠ 0
  stop : ∀ {t S}, Spot (Z.regs 0) (Z.tree 0) t .stop S → ∀ l, S.key l = false

/-- The regions of context `c` that lie at a fixed place: its private memory, and the places of the locks. -/
def Cast.Fixed (Z : Cast) (c : Nat) (r : Nat × Nat) : Prop :=
  (r = ((Z.img c).base, (Z.img c).marked) ∧ (Z.img c).marked ≠ 0) ∨
    c = 0 ∧ r.2 = 1 ∧ ∃ a, (Z.img 0).cell a = some r.1

/-- The regions of the thread that told `g`, made or not. -/
def Cast.Owns (Z : Cast) (g : Tale) (r : Nat × Nat) : Prop := Z.Fixed g.ctx r ∨ r ∈ g.rooms

/-- The regions of the thread that told `g` that are made and not ended. -/
def Cast.Hand (Z : Cast) (g : Tale) (r : Nat × Nat) : Prop :=
  (r = ((Z.img g.ctx).base, (Z.img g.ctx).marked) ∧ (Z.img g.ctx).marked ≠ 0 ∧ g.due ≠ .before ∧ g.due ≠ .left) ∨
    r ∈ g.line.used g.due ∨ g.ctx = 0 ∧ r.2 = 1 ∧ ∃ a, (Z.img 0).cell a = some r.1 ∧ g.line.regs.key a = true

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {γ γ' : Nat → Tale}
  {c d j k : Nat} {t u : S.Thread} {r q : Nat × Nat} {ls : List (Nat × Nat × Nat)} {g : Tale}

theorem Off.not_self (h : Off r r) (h0 : 0 < r.2) : False := h.elim
  (fun h => Nat.not_lt_of_le h (Nat.lt_add_of_pos_right h0)) fun h => Nat.not_lt_of_le h (Nat.lt_add_of_pos_right h0)

theorem Cast.Hand.owns (h : Z.Hand g r) : Z.Owns g r := by
  rcases h with ⟨h1, h2, _⟩ | h | ⟨h1, h2, a, h3, _⟩
  · exact .inl (.inl ⟨h1, h2⟩)
  · refine .inr ?_
    have h1 := g.line.used_sub g.due r h
    show r ∈ g.due.rooms g.line.rooms
    cases g.due <;> first | exact h1 | exact .tail _ h1
  · exact .inl (.inr ⟨h1, h2, a, h3⟩)

theorem Cast.Fixed.pos (h : Z.Fixed c r) : 0 < r.2 := by
  rcases h with ⟨rfl, h⟩ | ⟨_, h, _⟩
  · exact Nat.pos_of_ne_zero h
  · rw [h]
    exact Nat.one_pos

section plots

variable (L : Z.Latched Q) (P : Z.Plots ls)

include L

theorem Cast.Latched.at_cell {a x : Nat} (hc : Z.mem c) (h : (Z.img c).cell a = some x) :
    Z.Has (.cell a) ∧ x = Z.latch (.cell a) := L.cells c hc a x h

/-- One word is the place of one lock. -/
theorem Cast.Latched.cell_one {a b x : Nat} (hc : Z.mem c) (h : (Z.img c).cell a = some x)
    (h' : (Z.img c).cell b = some x) : a = b := by
  obtain ⟨h1, h2⟩ := L.at_cell hc h
  obtain ⟨h3, h4⟩ := L.at_cell hc h'
  cases L.single _ _ h1 h3 (h2.symm.trans h4)
  rfl

include P

theorem Cast.Fixed.below (h : Z.Fixed c r) (hc : Z.mem c) : r.1 + r.2 ≤ Z.top := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, h, a, h1⟩
  · exact P.under c hc
  · obtain ⟨h2, h3⟩ := L.at_cell hc h1
    rw [h, h3]
    exact (L.under _ h2).2.1

/-- Two regions at fixed places have no common word. -/
theorem Cast.Fixed.off (h : Z.Fixed c r) (h' : Z.Fixed d q) (hc : Z.mem c) (hd : Z.mem d) : (c = d ∧ r = q) ∨ Off r q :=
    by
  have cell : ∀ {a x e}, (Z.img 0).cell a = some x → Z.mem 0 → Z.mem e → x + 1 ≤ (Z.img e).base :=
    fun {a x e} h1 h0 he => by
      obtain ⟨h2, rfl⟩ := L.at_cell h0 h1
      exact P.first _ h2 e he
  obtain ⟨r1, r2⟩ := r
  obtain ⟨q1, q2⟩ := q
  rcases h with ⟨h1, _⟩ | ⟨rfl, h1, a, h2⟩ <;> rcases h' with ⟨h3, _⟩ | ⟨rfl, h3, b, h4⟩
  · cases h1
    cases h3
    by_cases he : c = d
    · subst he
      exact .inl ⟨rfl, rfl⟩
    · exact .inr (P.split c d hc hd he)
  · cases h1
    cases h3
    exact .inr (.inr (cell h4 hd hc))
  · cases h1
    cases h3
    exact .inr (.inl (cell h2 hc hd))
  · cases h1
    cases h3
    rcases Nat.lt_trichotomy r1 q1 with h5 | h5 | h5
    · exact .inr (.inl h5)
    · exact .inl ⟨rfl, by rw [h5]⟩
    · exact .inr (.inr h5)

/-- No word of a lock lies in a region at a fixed place. -/
theorem Cast.Fixed.no_lock (h : Z.Fixed c r) (hc : Z.mem c) {l : Nat} (hl : l ∈ Z.locks) :
    Off r (Z.latch (.next l), 2) := by
  obtain ⟨r1, r2⟩ := r
  rcases h with ⟨h1, _⟩ | ⟨rfl, h1, a, h2⟩
  · cases h1
    refine .inr ?_
    have h3 := P.first (.turn l) hl c hc
    rw [P.pair l hl] at h3
    exact h3
  · cases h1
    obtain ⟨h3, h4⟩ := L.at_cell hc h2
    have h5 : r1 ≠ Z.latch (.next l) := fun h => by cases L.single _ (.next l) h3 hl (h4.symm.trans h)
    have h6 : r1 ≠ Z.latch (.next l) + 1 := fun h => by
      cases L.single _ (.turn l) h3 hl (h4.symm.trans (h.trans (P.pair l hl).symm))
    rcases Nat.lt_or_gt_of_ne h5 with h7 | h7
    · exact .inl h7
    · exact .inr (Nat.lt_of_le_of_ne h7 (Ne.symm h6))

end plots

end Gabbro.Core.Lang.M0a.OnS
