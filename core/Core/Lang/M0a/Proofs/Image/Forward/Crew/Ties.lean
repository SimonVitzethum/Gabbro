module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Held
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Strides

/-
  A thread holds a lock in the books exactly while its lines hold it (`Tied`), step by step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Shifts)

/-- The thread that sees `σ` holds the locks its lines hold. -/
def Tied (σ : Sight) (g : Tale) : Prop := ∀ l, σ.stand l = .holds ↔ g.line.regs.mine l ≠ none

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {k l r : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {g g' : Tale} {m : S.SOp}

theorem _root_.Gabbro.Core.Lang.M0a.OnS.Notes.no_acquire {I : Img} {p : Pt} {u v : Mid} (h : Notes I p u m v) :
    m ≠ .acquire l r := by
  cases h with
  | more _ hs => cases hs <;> exact nofun
  | free => exact nofun

/-- An instruction that takes no lock and gives none back leaves what the lines hold; one that does changes that. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.holds (h : Z.Acts img Q μ ν o g g') (l : Nat) :
    (∀ r, img.ann μ.t.rip = some (.acquire l r) → g'.line.regs.mine l ≠ none) ∧
      (img.ann μ.t.rip = some (.release l) → g'.line.regs.mine l = none) ∧
      ((∀ r, img.ann μ.t.rip ≠ some (.acquire l r)) → img.ann μ.t.rip ≠ some (.release l) →
        g'.line.regs.mine l = g.line.regs.mine l) ∧ ¬ S.Ledger.Silent img μ := by
  have plain : ∀ {x : Option S.SOp} {M M' : Nat → Option Nat}, img.ann μ.t.rip = x → (∀ r, x ≠ some (.acquire l r)) →
      x ≠ some (.release l) → M' = M → (x ≠ none ∨ img.code μ.t.rip = some .syscall) →
      (∀ r, img.ann μ.t.rip = some (.acquire l r) → M' l ≠ none) ∧ (img.ann μ.t.rip = some (.release l) → M' l = none) ∧
      ((∀ r, img.ann μ.t.rip ≠ some (.acquire l r)) → img.ann μ.t.rip ≠ some (.release l) → M' l = M l) ∧
      ¬ S.Ledger.Silent img μ := fun h1 h2 h3 h4 h5 =>
    ⟨fun r h => absurd (h1.symm.trans h) (h2 r), fun h => absurd (h1.symm.trans h) h3, fun _ _ => congrFun h4 l,
      fun h => h5.elim (fun h6 => h6 (h1.symm.trans h.1)) h.2⟩
  cases h with
  | held h1 _ h2 | drop h1 _ _ h2 => exact plain h1.ann nofun nofun h2.mine (.inl nofun)
  | given h1 | enter h1 | leave h1 | lent h1 => exact plain h1.ann nofun nofun rfl (.inl nofun)
  | noted h1 _ h2 =>
    exact plain h1.ann (fun r h => h2.no_acquire (Option.some.inj h)) (fun h => h2.no_release (Option.some.inj h))
      h2.keeps.2.1 (.inl nofun)
  | map h1 _ h2 | noRoom h1 _ h2 | send h1 _ _ _ _ h2 | look h1 _ h2 | miss h1 _ h2 | wait h1 h2 | intr h1 h2
  | exit h1 _ _ _ h2 => exact plain h1.ann nofun nofun h2.mine (.inr h1.code)
  | asked h1 | unmap h1 => exact plain h1.ann nofun nofun rfl (.inr h1.code)
  | denied h1 _ h2 => exact plain h1.ann nofun nofun h2.keeps.2.2.1 (.inr h1.code)
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => exact plain h1.ann nofun nofun rfl (.inr h1.code)
  | @lock c J R V N L l' w on k K _ h1 h2 =>
    cases h2 with
    | lock h3 h4 h5 =>
      refine ⟨fun r h => ?_, fun h => (by cases h1.ann.symm.trans h), fun h _ => ?_,
        fun h => (by cases h1.ann.symm.trans h.1)⟩
      · cases h1.ann.symm.trans h
        show (if _ then _ else _) ≠ none
        rw [if_pos rfl]
        exact nofun
      · exact if_neg fun hl : l = l' => h _ (by rw [hl]; exact h1.ann)
  | @unlock c J R V N L l' w on k K _ h1 h2 =>
    cases h2 with
    | unlock h3 h4 =>
      refine ⟨fun r h => (by cases h1.ann.symm.trans h), fun h => ?_, fun _ h => ?_,
        fun h => (by cases h1.ann.symm.trans h.1)⟩
      · cases h1.ann.symm.trans h
        exact if_pos rfl
      · exact if_neg fun hl : l = l' => h (by rw [hl]; exact h1.ann)

/-- **What a thread holds its lines hold, step by step.** -/
theorem Tied.turn (h : Tied μ (γ k)) (hT : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hS : Shifts img μ ν) :
    Tied ν (γ' k) := by
  intro l
  rcases hT.tale with ⟨v, hv, ha⟩ | ⟨h1, _, h2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ha.holds l
    rw [show ({ γ k with line := v } : Tale).line.regs.mine = (γ k).line.regs.mine from hushes_mine hv] at h3
    rcases hS l with ⟨a1, a2, a3⟩ | ⟨a1, r, a2⟩ | ⟨a1, a2⟩ | ⟨a1, _⟩
    · rw [a1, h3 a2 a3]
      exact h l
    · exact iff_of_true a1 (h1 r a2)
    · exact iff_of_false (by rw [a1]; exact nofun) fun h => h (h2 a2)
    · exact absurd a1 h4
  · rw [h2]
    have hn := h1.1.1
    rcases hS l with ⟨a1, _⟩ | ⟨_, r, a2⟩ | ⟨_, a2⟩ | ⟨_, a2⟩
    · rw [a1]
      exact h l
    · cases hn.symm.trans a2
    · cases hn.symm.trans a2
    · refine iff_of_false ?_ fun h3 => ?_
      · rcases a2 with ⟨_, _, a3⟩ | ⟨_, a3⟩ <;> rw [a3] <;> exact nofun
      · have h4 := (h l).mpr h3
        rcases a2 with ⟨a3, _⟩ | ⟨⟨_, a3⟩, _⟩ <;> cases a3.symm.trans h4

/-- An instruction that shows something is done in no queue. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.poised (ha : Z.Acts img Q μ ν o g g') (h : Unhurried img μ)
    (hS : Shifts img μ ν) (l : Nat) : ν.stand l = .out ∨ ν.stand l = .holds := by
  rcases hS l with ⟨a1, a2, _⟩ | ⟨a1, _⟩ | ⟨a1, _⟩ | ⟨a1, _⟩
  · rw [a1]
    exact (h l).resolve_left fun ⟨r, h1⟩ => a2 r h1
  · exact .inr a1
  · exact .inl a1
  · exact absurd a1 (ha.holds l).2.2.2

end Gabbro.Core.Lang.M0a.OnS.Forward
