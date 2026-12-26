module

public import Core.Lang.M0a.Proofs.Image.Sim.Lines
public import Core.Lang.M0a.Proofs.Live.Stops

/-
  The steps of the lines come to an end: every loop of the tree has a well-founded pass, and every other line goes to
  a smaller tree.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

/-- `v` is a step of the lines behind `u`, or an instruction line alone lies between, whatever rooms are left then. -/
inductive Down : Mid → Mid → Prop
  | step {u v : Mid} {e : Option Deed} : u.Step e v → Down v u
  | does {R S : Regs} {B B' : Nat → Nat} {L L' : List (Nat × Nat)} {a : Atom} {k : KCode} {K : List KCode}
      {ev : List Exchange} : a.Does R ev S → Down ⟨S, B', L', k, K, false⟩ ⟨R, B, L, .atom a k, K, false⟩

variable {R S : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {k : KCode} {tr : List Exchange}

theorem ends_over : Acc Down ⟨R, B, L, k, K, true⟩ := .intro _ fun _ h => by
  cases h with
  | step h => cases h

/-- What is no instruction line only steps. -/
theorem Down.to_step {u v : Mid} (h : Down v u) (hn : ∀ a k, u.now ≠ .atom a k) : ∃ e, u.Step e v := by
  cases h with
  | step h => exact ⟨_, h⟩
  | does => exact absurd rfl (hn _ _)

/-- From a place the steps end where they end from every way out of the block. -/
theorem KCode.ends : ∀ (k : KCode), k.Stops → ∀ (R : Regs) (B : Nat → Nat) (L : List (Nat × Nat)) (K : List KCode),
    (∀ S B L tr, Lines R k tr (.fin S) → Acc Down ⟨S, B, L, .done, K, false⟩) → Acc Down ⟨R, B, L, k, K, false⟩
  | .done, _, R, B, L, K, h => h R B L [] (.done R)
  | .set r e k, hs, R, B, L, K, h => by
    refine .intro _ fun v hv => ?_
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv
    exact KCode.ends k hs _ _ _ _ fun S B L tr hl => h S B L tr (.set hl)
  | .atom a k, hs, R, B, L, K, h => by
    have go : ∀ {S : Regs} {ev : List Exchange} (B : Nat → Nat) (L : List (Nat × Nat)), a.Does R ev S →
        Acc Down ⟨S, B, L, k, K, false⟩ := fun B L hd =>
      KCode.ends k hs _ _ _ _ fun S B L tr hl => h S B L _ (.atom hd hl)
    refine .intro _ fun v hv => ?_
    cases hv with
    | does hd => exact go _ _ hd
    | step hv =>
    cases hv with
    | load h1 h2 => exact go _ _ (.load h1 h2)
    | store h1 h2 => exact go _ _ (.store h1 h2)
    | room h1 _ => exact go _ _ (.granted h1)
    | noRoom h1 => exact go _ _ (.refused h1)
    | drop h1 => exact go _ _ (.free h1)
    | send h1 => exact go _ _ (.send h1)
    | ask => exact go _ _ .ask
    | take h1 => exact go _ _ (.take h1)
    | present => exact go _ _ .present
    | payload => exact go _ _ .payload
    | held h1 => exact go _ _ (.assert h1)
    | stop => exact ends_over
  | .cond r x k, hs, R, B, L, K, h => by
    refine .intro _ fun v hv => ?_
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv with
    | skip h0 =>
      exact KCode.ends k hs.2 _ _ _ _ fun S B L tr hl => h S B L _ (.cond (by rw [if_pos h0]; exact .done R) hl)
    | enter h0 =>
      refine KCode.ends x hs.1 _ _ _ _ fun S B L tr hl => .intro _ fun v hv => ?_
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact KCode.ends k hs.2 _ _ _ _ fun S B L tr hl' => h S B L _ (.cond (by rw [if_neg h0]; exact hl) hl')
  | .alt r x e k, hs, R, B, L, K, h => by
    refine .intro _ fun v hv => ?_
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv with
    | other h0 =>
      refine KCode.ends e hs.2.1 _ _ _ _ fun S B L tr hl => .intro _ fun v hv => ?_
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact KCode.ends k hs.2.2 _ _ _ _ fun S B L tr hl' => h S B L _ (.alt (by rw [if_pos h0]; exact hl) hl')
    | one h0 =>
      refine KCode.ends x hs.1 _ _ _ _ fun S B L tr hl => .intro _ fun v hv => ?_
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact KCode.ends k hs.2.2 _ _ _ _ fun S B L tr hl' => h S B L _ (.alt (by rw [if_neg h0]; exact hl) hl')
  | .loop r x k, hs, R, B, L, K, h => by
    revert B L h
    induction R using hs.1.wf.induction with
    | h R ih =>
    intro B L h
    refine .intro _ fun v hv => ?_
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv with
    | leave h0 => exact KCode.ends k hs.2.2 _ _ _ _ fun S B L tr hl => h S B L _ (.loopEnd h0 hl)
    | again h0 =>
      refine KCode.ends x hs.2.1 _ _ _ _ fun S B L tr hl => .intro _ fun v hv => ?_
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact ih S ⟨h0, _, hl⟩ _ _ fun S B L tr hl' => h S B L _ (.loopPass h0 hl hl')

/-- The steps of a whole tree end. -/
theorem KCode.Stops.ends (h : k.Stops) : Acc Down ⟨R, B, L, k, [], false⟩ :=
  KCode.ends k h _ _ _ _ fun _ _ _ _ _ => .intro _ fun _ h => let ⟨_, h⟩ := h.to_step nofun; nomatch h

end Gabbro.Core.Lang.M0a.OnS
