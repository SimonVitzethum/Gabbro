module

public import Core.Lang.M0a.Proofs.Front.Words
public import Core.Lang.M0a.Proofs.Keep.Loop
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  A program that never goes wrong and the lines of its text have the same runs.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- No run of a context goes wrong: what the checker decides. -/
def Prog.Sound (p : Prog) (c : Ctx) : Prop := ∀ tr, ¬ Run (p.numberAt c) [] (p.bodyOf c) tr .wrong

/-- The registers at the start. -/
def Regs.zero : Regs := ⟨fun _ => 0, fun _ => none, fun _ => none, fun _ => false, fun _ => none, []⟩

theorem fit_zero {num : Numbers} (hn : num.locks = []) : Fit num [] 0 [] Regs.zero :=
  ⟨.nil, ⟨fun _ => word_pos, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ h => (by cases h), .nil,
    ⟨rfl, fun _ h => absurd h (hn ▸ List.not_mem_nil), fun _ => rfl, fun _ h => absurd h (hn ▸ List.not_mem_nil),
      fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ h =>
        absurd h (hn ▸ List.not_mem_nil)⟩

variable {p : Prog}

theorem Prog.numberAt_of (p : Prog) (c : Ctx) : (p.numberAt c).of = p.numberOf := by
  rw [Prog.numberAt]
  split <;> rfl

/-- The locks of a context are locks of the program. -/
theorem Prog.numberAt_sub (p : Prog) (c : Ctx) : (p.numberAt c).locks ⊆ p.latches.map Prod.snd := by
  rw [Prog.numberAt]
  split
  · exact fun _ => id
  · exact p.gifts_sub _

theorem Prog.numberAt_pos {l : Nat} {c : Ctx} (h : l ∈ (p.numberAt c).locks) : l ≠ 0 :=
  Nat.ne_of_gt (Prog.lock_bounds (p.numberAt_sub c h)).1

/-- The handle registers of the locks come before the first register for a name. -/
theorem Prog.numberAt_base {l : Nat} {c : Ctx} (h : l ∈ (p.numberAt c).locks) : l < p.base := by
  have := (Prog.lock_bounds (p.numberAt_sub c h))
  rw [Prog.base, if_neg fun h => by
    rw [List.isEmpty_iff.mp h] at this
    exact Nat.not_succ_le_zero 0 (Nat.le_trans this.1 this.2)]
  omega

theorem Prog.Ok.numbersSmall (hp : p.Ok) (c : Ctx) : (p.numberAt c).Small := by
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · show (p.numberAt c).of x < _
    rw [p.numberAt_of]
    exact hp.number_lt x
  all_goals rw [Prog.numberAt]
  all_goals split
  · exact fun c _ h => p.giftsTo_sub c h
  · exact fun _ _ h => nomatch h
  · rw [show p.number.drops ++ p.number.backs = p.latches.map Prod.snd ++ [] from rfl, List.append_nil]
    exact fun _ => id
  · exact fun _ => id
  · rw [show p.number.drops ++ p.number.backs = p.latches.map Prod.snd ++ [] from rfl, List.append_nil]
    exact p.latches_nodup
  · exact p.gifts_nodup _

/-- A context that never goes wrong and the lines of its body do the same exchanges and come to the same ends: each run
    of the one has a run of the other. -/
theorem Prog.Ok.lines (hp : p.Ok) (hn : p.locks = []) {c : Ctx} (hs : p.Sound c) :
    Both (Run (p.numberAt c) [] (p.bodyOf c)) (Lines Regs.zero ((p.bodyOf c).low (p.numberAt c) [] 0).1)
      (After (p.numberAt c) [] 0 Regs.zero) :=
  keeps_body (hp.numbersSmall c) _ [] 0 [] Regs.zero (fit_zero (by
    rw [p.numberAt_none hn, Prog.number, p.latches_none hn]
    rfl)) hs

end Gabbro.Core.Lang.M0a
