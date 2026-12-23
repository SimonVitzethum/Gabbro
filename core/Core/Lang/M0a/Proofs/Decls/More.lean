module

public import Core.Lang.M0a.Proofs.Decls.Program

/-
  What the checker found of a statement of a thin form, one constructor for each form it accepts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The checker accepts a statement of a thin form at `p`, with the ends `ws`. -/
inductive MoreOk (g : Decls) (p : Place) (e k : Body) (ws : List Place) : Form → List Name → List Num → Body → Prop
  | start {j w : Name} {b : Body} : b.isDone = true → g.workers.contains w = true → e.check g p = .ok [] →
      newName g p.vars j = .ok () → k.check g { p with vars := ⟨j, .ctx, .const 0⟩ :: p.vars } = .ok ws →
      MoreOk g p e k ws .start [j, w] [] b
  | wait {j n : Name} {t : Term} {b : Body} : b.isDone = true → e.isDone = true →
      findSlot p.vars j = some ⟨n, .ctx, t⟩ → k.check g { p with vars := goneSlot p.vars j } = .ok ws →
      MoreOk g p e k ws .wait [j] [] b

theorem more_ok {g : Decls} {p : Place} {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b e k : Body}
    {ws : List Place} (hc : (Body.more f on xs es b e k).check g p = .ok ws) : MoreOk g p e k ws f xs es b := by
  unfold Body.check at hc
  split at hc
  · obtain ⟨_, h1, h2⟩ := bind_ok hc
    obtain ⟨_, h3, h4⟩ := bind_ok h2
    obtain ⟨vs, h5, h6⟩ := bind_ok h4
    obtain ⟨_, h7, h8⟩ := bind_ok h6
    obtain ⟨_, h9, h10⟩ := bind_ok h8
    obtain ⟨h11, h12⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
    rw [List.isEmpty_iff.mp h11]
    exact .start h12 (need_ok h3) (List.isEmpty_iff.mp (need_ok h7) ▸ h5) h9 h10
  · obtain ⟨_, h1, h2⟩ := bind_ok hc
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
    obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h3
    rw [List.isEmpty_iff.mp h5]
    split at h2
    · rename_i hf
      exact .wait h6 h4 hf h2
    · cases h2
    · cases h2
  · cases hc

end Gabbro.Core.Lang.M0a
