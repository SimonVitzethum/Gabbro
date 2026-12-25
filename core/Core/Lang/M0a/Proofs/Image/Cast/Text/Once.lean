module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Goes
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Latched
public import Core.Lang.M0a.Proofs.Image.OnA.Voiced

/-
  The rig of a program is what its images are made of (`Prog.Ok.cast_fits`), and no context looks for an answer it did
  not ask for or has taken (`Prog.Ok.once`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Exchanges among which nothing asks or looks. -/
theorem voiced_still : ∀ {t : List Exchange}, (∀ x ∈ t, x.OfOrder ∨ x.OfEnd) → ∀ A, Voiced A t
  | [], _, _ => trivial
  | x :: t, h, A => by
    have h1 := voiced_still (t := t) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := h x List.mem_cons_self
    cases x <;> first | exact h1 _ | exact (h2.elim id id : False).elim

variable {p : Prog} (hp : p.Ok)

include hp

/-- **A context looks for an answer it asked for and has not taken.** -/
theorem Prog.Ok.once : p.rig.Once := fun c hc t m r S hs => by
  have h1 := hs.cut (.take (w := none) nofun)
  refine ⟨?_, steady_look (hp.looks c hc (Regs.begin_new _) h1)⟩
  obtain ⟨t₁, t₂, o, h2, h3, h4⟩ := hp.parts hc (Regs.begin_new _) h1
  refine (voiced_last (A := []) (w := none) ?_).elim id nofun
  rw [h2]
  refine voiced_join (voiced_still h3.mem _) ?_
  rcases h4 with rfl | ⟨_, _, h4, _⟩
  · exact trivial
  · exact (run_voiced h4 nofun).1

/-- **The rig of a program and the images of its contexts are of one tree.** -/
theorem Prog.Ok.cast_fits : (p.cast hp).Fits p.rig where
  tree := rfl
  gifts := rfl
  crew _ := Iff.rfl
  keys c hc t a S hs hk := by
    obtain ⟨rfl, h1⟩ := (hp.spot hc (Regs.begin_new _) hs).2 hk
    exact OnS.lock_cell (hs.taken (fun _ => rfl) h1) fun h0 => by
      subst h0
      cases (OnS.zero_key hc hs).symm.trans hk

end Gabbro.Core.Lang.M0a
