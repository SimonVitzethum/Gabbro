module

public import Core.Lang.M0a.Proofs.Keep.Loop
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  A program that never goes wrong and the lines of its text have the same runs.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- No run of the program goes wrong: what the checker decides. -/
def Prog.Sound (p : Prog) : Prop := ∀ tr, ¬ p.Runs p.number tr .wrong

theorem Prog.Sound_erfuellbar : ∃ p : Prog, p.Sound :=
  ⟨⟨false, [], [], [], [], [], .ret⟩, fun _ h => by cases h with | wrong h => exact h⟩

/-- The registers at the start. -/
def Regs.zero : Regs := ⟨fun _ => 0, fun _ => none, fun _ => none⟩

theorem fit_zero : Fit [] 0 [] Regs.zero :=
  ⟨.nil, ⟨fun _ => word_pos, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ h => (by cases h), .nil⟩

variable {p : Prog}

theorem Prog.Ok.links_short (hp : p.Ok) : p.links.length ≤ textLimit := by
  have h1 := length_front p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers
  have h2 := coreText_length p.headLines p.code
  have h3 := hp.short
  rw [show p.text = coreText p.headLines p.code from rfl] at h3
  rw [← Prog.headLines_eq, List.length_map] at h1
  omega

/-- The number of a channel or question is a word. -/
theorem Prog.Ok.number_lt (hp : p.Ok) (x : Name) : p.number x < wordBound := by
  have h1 : (p.links.map Link.name).findIdx (· == x) ≤ p.links.length := by
    have := List.findIdx_le_length (xs := p.links.map Link.name) (p := (· == x))
    rwa [List.length_map] at this
  have h2 := hp.links_short
  have h3 : textLimit + 1 < wordBound := by
    have h : textLimit + 1 ≤ 32 * textLimit := by
      have h : 1 ≤ 31 * textLimit := Nat.mul_pos (Nat.succ_pos 30) (Nat.two_pow_pos _)
      rw [Nat.succ_mul 31, Nat.add_comm]
      exact Nat.add_le_add_right h textLimit
    exact Nat.lt_of_le_of_lt h textLimit_lt.2
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (h1.trans h2)) h3

/-- A program in order that never goes wrong and the lines of its body do the same exchanges and come to the same ends:
    each run of the one has a run of the other. -/
theorem Prog.Ok.lines (hp : p.Ok) (hs : p.Sound) :
    Both (p.Runs p.number) (Lines Regs.zero p.lowBody.1) (After [] 0 Regs.zero) :=
  keeps_body hp.number_lt p.body [] 0 [] Regs.zero fit_zero hs

end Gabbro.Core.Lang.M0a
