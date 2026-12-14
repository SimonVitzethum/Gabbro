module

public import Core.Trusted.Proofs.K3.B.CoupleB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Determinacy of the next event at `p0` (assignment K3-B4): from phase-related controls, the
  events the two threads produce at a common index agree whenever their picks at that index
  match, since every classified event's content is forced by the phase, the timeline state
  before it, and (for a transient run) its script.
-/

/-- The send of `p0` is a program event of context `0`. -/
theorem progCtx_p0_send : progCtx (M0.decl p0) (.send 0 ⟨0, 0, 0⟩ 0 false none) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- A tick of `p0` is a program event of context `0`. -/
theorem progCtx_p0_tick (d : Nat) : progCtx (M0.decl p0) (.tick 0 d) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- A touch of `p0` is no program event. -/
theorem progCtx_p0_touch (cell w : Nat) : progCtx (M0.decl p0) (.touch 0 cell w) = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- A transient run of `p0` is no program event. -/
theorem progCtx_p0_spec (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) :
    progCtx (M0.decl p0) (.spec 0 pc n cell w sc ds) = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- An answer to `p0` is no program event. -/
theorem progCtx_p0_recv (m : Message) : progCtx (M0.decl p0) (.recv 0 m) = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- A crash is no program event. -/
theorem progCtx_p0_crash : progCtx (M0.decl p0) .crash = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- Noise of the hardware is no program event. -/
theorem progCtx_p0_noise (cell w : Nat) : progCtx (M0.decl p0) (.noise cell w) = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- A write-back of the hardware is no program event. -/
theorem progCtx_p0_writeBack (l : Nat) : progCtx (M0.decl p0) (.writeBack l) = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- An answer at label `0` shows in its pick at every level. -/
theorem pickB_recv_p0 {ℓ : Nat} {z : Execution} {m : Message} (hl : m.label = 0) :
    pickB (M0.decl p0) ℓ z (.recv 0 m) = .recv 0 m := by
  simp only [pickB, hl, Flows, Nat.zero_and, ↓reduceIte]

/-- Phase `0` stands at address `0`. -/
theorem pc_eq_zero_of_bPhase_zero {hw : Hw} {t : TCtl} (ht : BInvD hw t)
    (h : bPhase t = 0) : t.pc = 0 := by
  rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1
  · exact h1.2.1
  · rw [h] at h1
    cases h1.1
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph

/-- Phase `1` stands at address `1`. -/
theorem pc_eq_one_of_bPhase_one {hw : Hw} {t : TCtl} (ht : BInvD hw t)
    (h : bPhase t = 1) : t.pc = 1 := by
  rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1
  · rw [h] at h1
    cases h1.1
  · exact h1.2.1
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph

end Gabbro.Core.Goal
