module

public import Core.Lang.M0a.Proofs.Goal.Words
public import Core.Lang.M0a.Proofs.Keep.Loop
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  A program that never goes wrong and the lines of its text have the same runs.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- No run of a context goes wrong: what the checker decides. -/
def Prog.Sound (p : Prog) (c : Ctx) : Prop := ∀ tr, ¬ Run p.number [] (p.bodyOf c) tr .wrong

/-- The registers at the start. -/
def Regs.zero : Regs := ⟨fun _ => 0, fun _ => none, fun _ => none⟩

theorem fit_zero : Fit [] 0 [] Regs.zero :=
  ⟨.nil, ⟨fun _ => word_pos, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ h => (by cases h), .nil⟩

variable {p : Prog}

/-- A context that never goes wrong and the lines of its body do the same exchanges and come to the same ends: each run
    of the one has a run of the other. -/
theorem Prog.Ok.lines (hp : p.Ok) {c : Ctx} (hs : p.Sound c) :
    Both (Run p.number [] (p.bodyOf c)) (Lines Regs.zero ((p.bodyOf c).low p.number [] 0).1) (After [] 0 Regs.zero) :=
  keeps_body hp.number_lt _ [] 0 [] Regs.zero fit_zero hs

end Gabbro.Core.Lang.M0a
