module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Answers.Current
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Once
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Program

/-
  No context of a program of today waits for an answer, and none looks for one it has taken.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core

variable {p : Prog}

/-- What every program in order keeps to, for its answers to be the last ones. -/
theorem Prog.Ok.fresh (hp : p.Ok) : (p.cast hp).Fresh where
  never {c} _ := fun ⟨m, hm⟩ => by
    obtain ⟨ro, h1, h2, _⟩ := hp.roles c
    exact h1.awake h2 (fun r h3 h4 => by cases h3.symm.trans h4) m hm
  look hm hs := (hp.once _ hm hs).2

end Gabbro.Core.Lang.M0a.OnS
