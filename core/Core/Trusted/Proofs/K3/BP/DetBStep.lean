module

public import Core.Trusted.Proofs.K3.BP.DetB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Emitting the send from an invariant control at `0` leaves the strengthened invariant,
    with the send's view and touch from the all-zero control. -/
theorem bInvD_emit_send {hw : Hw} {t : TCtl} (ht : BInvD hw t) (hpc : t.pc = 4)
    {dm w : Nat} (hdm : dm = 0) :
    BInvD hw { t.next with owed := some (⟨.send 0 0 0 0 false none,
      t.view (.send 0 0 0 0 false none),
      t.touchOf t.next (.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩ : Pending) } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext h1
  have hpcnext : t.next.pc = 5 := by
    show t.pc + 1 = 5
    rw [hpc]
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
  · exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩)
  · intro p' hp'
    have hpe : p' = ⟨.send 0 0 0 0 false none, t.view (.send 0 0 0 0 false none),
        t.touchOf t.next (.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_, ?_⟩
    · intro _
      constructor
      · simp only [TCtl.view, hpc, hfreg, touchAddr_p0 _ (Or.inl rfl),
          cellBases_p0 _ (Or.inl rfl)]
      · have hfregnext : t.next.reg = fun _ => 0 := funext h1
        simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfregnext, touchAddr_p0 _ (Or.inl rfl),
          cellBases_p0 _ (Or.inl rfl), takenPayload_p0 _ (Or.inl rfl)]
    · intro hins
      cases hins
    · intro hins
      cases hins

/-- The silent jump from an invariant control at `1` leaves the strengthened invariant, with
    the jump's view and touch from the all-zero control. -/
theorem bInvD_silent_jump {hw : Hw} {t : TCtl} (ht : BInvD hw t) (hpc : t.pc = 5)
    {dm w : Nat} (hdm : dm = 0) :
    BInvD hw { { t with pc := 3 } with owed := some (⟨.jump 3, t.view (.jump 3),
      t.touchOf { t with pc := 3 } (.jump 3),
      hw.timingCell dm, w, false⟩ : Pending) } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext h1
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))
  · intro p' hp'
    have hpe : p' = ⟨.jump 3, t.view (.jump 3), t.touchOf { t with pc := 3 } (.jump 3),
        hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_, ?_⟩
    · intro hins
      cases hins
    · intro _
      constructor
      · simp only [TCtl.view, hpc, hfreg, touchAddr_p0 _ (Or.inr (Or.inl rfl)),
          cellBases_p0 _ (Or.inr (Or.inl rfl))]
      · have hfreg' : ({ t with pc := 3 } : TCtl).reg = fun _ => 0 := funext h1
        simp only [TCtl.touchOf, hpc, hfreg, hfreg', touchAddr_p0 _ (Or.inr (Or.inl rfl)),
          cellBases_p0 _ (Or.inr (Or.inl rfl)), takenPayload_p0 _ (Or.inr (Or.inl rfl))]
    · intro hins
      cases hins

/-- The send of `p0` is a program event of context `0`. -/
theorem progCtx_p0_send : progCtx (M0.decl p0) (.send 0 ⟨0, 0, 0⟩ 0 false none) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1] <;> rfl

/-- A tick of `p0` is a program event of context `0`. -/
theorem progCtx_p0_tick (d : Nat) (rd : Bool) : progCtx (M0.decl p0) (.tick 0 d rd) = some 0 := by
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

/-- A drain of the hardware is no program event. -/
theorem progCtx_p0_drainDev (l : Nat) : progCtx (M0.decl p0) (.drainDev l) = none := by
  simp only [progCtx, programEv, Ev.ctx, p0_declAt.1, Ev.acts, Ev.timing,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-- An answer at label `0` shows in its pick at every level. -/
theorem pickB_recv_p0 {ℓ : Nat} {z : Execution} {m : Message} (hl : m.label = 0) :
    pickB (M0.decl p0) ℓ z (.recv 0 m) = .recv 0 m := by
  simp only [pickB, hl, Flows, Nat.zero_and, ↓reduceIte]

/-- Phase `0` stands at address `0`. -/
theorem pc_eq_zero_of_bPhase_zero {hw : Hw} {t : TCtl} (ht : BInvD hw t)
    (h : bPhase t = 0) : t.pc = 3 := by
  rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact h1.2.1
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨hph, -, -⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨hph, -, -⟩ := h1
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
    (h : bPhase t = 1) : t.pc = 4 := by
  rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · obtain ⟨hph, -, -⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, hpc, -⟩ := h1
    exact hpc
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨hph, -, -⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨hph, -, -⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph
  · obtain ⟨-, -, -, -, -, hph⟩ := h1
    rw [h] at hph
    cases hph

/-- The phase after a tick: the write's at `2`, the send's at `5`, the jump's at `8`, with
    the instruction and address of the ticked control. -/
theorem bPhase_tick_post {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    (bPhase { t with owed := some { p with ticked := true } } = 2 ∧ p.ins = .const 0 0 ∧
      t.pc = 4) ∨
    (bPhase { t with owed := some { p with ticked := true } } = 5 ∧
      p.ins = .send 0 0 0 0 false none ∧ t.pc = 5) ∨
    (bPhase { t with owed := some { p with ticked := true } } = 8 ∧ p.ins = .jump 3 ∧
      t.pc = 3) := by
  rcases bInvD_phase ht with h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', hins, -, hpc, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    subst hpp
    exact Or.inl ⟨by simp only [bPhase, hins, hpc, ↓reduceIte] <;> rfl, hins, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', hins, -, hpc, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inl ⟨by simp only [bPhase, hins, hpc, ↓reduceIte] <;> rfl, hins, hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', hins, -, hpc, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inr ⟨by simp only [bPhase, hins, hpc, ↓reduceIte] <;> rfl, hins, hpc⟩)
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'

/-- The phase after a touch: the write's at `3`, the send's at `6`, the jump's at `0`, with
    the instruction and address of the touched control. -/
theorem bPhase_touch_post {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    (bPhase { t with owed := none } = 3 ∧ p.ins = .const 0 0 ∧ t.pc = 4) ∨
    (bPhase { t with owed := none } = 6 ∧ p.ins = .send 0 0 0 0 false none ∧ t.pc = 5) ∨
    (bPhase { t with owed := none } = 0 ∧ p.ins = .jump 3 ∧ t.pc = 3) := by
  rcases bInvD_phase ht with h | h | h | h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', h0', hins, -, hpc, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    subst hpp
    exact Or.inl ⟨by simp only [bPhase, hpc, ↓reduceIte] <;> rfl, hins, hpc⟩
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', h0', hins, -, hpc, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inl ⟨by simp only [bPhase, hpc, ↓reduceIte] <;> rfl, hins, hpc⟩)
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', h0', hins, -, hpc, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    subst hpp
    exact Or.inr (Or.inr ⟨by simp only [bPhase, hpc, ↓reduceIte] <;> rfl, hins, hpc⟩)

/-- A touch of `p0` shows in its pick only as a mark of its context. -/
theorem pickB_touch_p0 {ℓ : Nat} {z : Execution} {cell w : Nat} :
    pickB (M0.decl p0) ℓ z (.touch 0 cell w) =
      .mark 0 ((Ev.touch 0 cell w).ctorIdx + 1) := by
  show (if (M0.decl p0).outside 0 = true then Ev.touch 0 cell w
    else Ev.mark 0 ((Ev.touch 0 cell w).ctorIdx + 1)) = _
  rw [p0_declAt.1 0]
  rfl

/-- The silent write from an invariant control at `3` leaves the strengthened invariant, with
    the write's view and touch from the all-zero control. -/
theorem bInvD_silent_const {hw : Hw} {t : TCtl} (ht : BInvD hw t) (hpc : t.pc = 3)
    {dm w : Nat} (hdm : dm = 0) :
    BInvD hw { (t.put 0 0 t.ctlLab).next with owed := some (⟨.const 0 0, t.view (.const 0 0),
      t.touchOf (t.put 0 0 t.ctlLab).next (.const 0 0),
      hw.timingCell dm, w, false⟩ : Pending) } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext h1
  have hpcnext : (t.put 0 0 t.ctlLab).next.pc = 4 := by
    show t.pc + 1 = 4
    rw [hpc]
  refine ⟨⟨fun r => ?_, fun r => ?_, fun r => ?_, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
  · show (if r = 0 then 0 % 2 ^ 64 else t.reg r) = 0
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte, Nat.zero_mod]
    · rw [if_neg hr]
      exact h1 r
  · show (if r = 0 then t.ctlLab else t.lab r) = 0
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte, TCtl.ctlLab, h8, List.foldl_nil]
    · rw [if_neg hr]
      exact h2 r
  · show (if r = 0 then false else t.rel r) = false
    by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte]
    · rw [if_neg hr]
      exact h3 r
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩)))))
  · intro p' hp'
    have hpe : p' = ⟨.const 0 0, t.view (.const 0 0),
        t.touchOf (t.put 0 0 t.ctlLab).next (.const 0 0), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_, ?_⟩
    · intro hins
      cases hins
    · intro hins
      cases hins
    · intro _
      constructor
      · simp only [TCtl.view, hpc, hfreg, touchAddr_p0 _ (Or.inr (Or.inr rfl)),
          cellBases_p0 _ (Or.inr (Or.inr rfl))]
      · have hfreg' : ((t.put 0 0 t.ctlLab).next).reg = fun _ => 0 := funext fun r => by
          show (if r = 0 then 0 % 2 ^ 64 else t.reg r) = 0
          by_cases hr : r = 0
          · subst hr
            simp only [↓reduceIte, Nat.zero_mod]
          · rw [if_neg hr]
            exact h1 r
        simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfreg',
          touchAddr_p0 _ (Or.inr (Or.inr rfl)), cellBases_p0 _ (Or.inr (Or.inr rfl)),
          takenPayload_p0 _ (Or.inr (Or.inr rfl))]

end Gabbro.Core.Goal
