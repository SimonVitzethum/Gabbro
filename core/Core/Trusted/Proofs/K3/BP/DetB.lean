module

public import Core.Trusted.Proofs.K3.B.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Determinacy equipment for machine B at `p0` (assignment K3-B4): the phase of a thread control
  in the send/jump cycle, a strengthening of `BInv` pinning the owed tick's view, touch and
  timing cell, the fixed starting domain, and the prefix-invariance of timing-cell states.
-/

/-- The phase of a `p0` thread control in the cycle: before the send (`0`), after its touch at
    the jump (`1`), owing the send's tick (`2`) or touch (`3`), owing the jump's tick (`4`) or
    touch (`5`). -/
def bPhase (t : TCtl) : Nat :=
  match t.owed with
  | none => if t.pc = 3 then 0 else 1
  | some p => if t.pc = 3 then (if p.ticked then 5 else 4) else if p.ticked then 3 else 2

/-- Two controls are phase-related when they stand in the same phase, or one stands after the
    send's touch (`1`) and the other has already taken the invisible silent jump step (`4`):
    the silent step has no event, so a derivation may take it before or after an answer. -/
def BRel (t t2 : TCtl) : Prop :=
  bPhase t = bPhase t2 ∨ (bPhase t = 1 ∧ bPhase t2 = 4) ∨ (bPhase t = 4 ∧ bPhase t2 = 1)

/-- The strengthened invariant: beyond `BInv`, an owed instruction's view and touch are those of
    its instruction from the all-zero control, and its timing cell is that of domain `0`. -/
def BInvD (hw : Hw) (t : TCtl) : Prop :=
  BInv t ∧ ∀ p, t.owed = some p →
    p.cell = hw.timingCell 0 ∧
    (p.ins = .send 0 0 0 0 false none →
      p.view = ⟨3, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨3, 4, 0, fun _ => 0, fun _ => 0, [], 0⟩) ∧
    (p.ins = .jump 3 →
      p.view = ⟨4, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨4, 3, 0, fun _ => 0, fun _ => 0, [], 0⟩)

/-- The six phases of a strengthened-invariant control, with their addresses and owed shapes. -/
theorem bInvD_phase {hw : Hw} {t : TCtl} (ht : BInvD hw t) :
    (bPhase t = 0 ∧ t.pc = 3 ∧ t.owed = none) ∨
    (bPhase t = 1 ∧ t.pc = 4 ∧ t.owed = none) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = false ∧
      t.pc = 4 ∧ bPhase t = 2) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = true ∧
      t.pc = 4 ∧ bPhase t = 3) ∨
    (∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = false ∧ t.pc = 3 ∧
      bPhase t = 4) ∨
    ∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = true ∧ t.pc = 3 ∧
      bPhase t = 5 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, howed⟩, -⟩ := ht
  rcases howed with ⟨h0, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩
  · rcases hpc with hpc | hpc
    · exact Or.inl ⟨by simp only [bPhase, h0, hpc] <;> rfl, hpc, h0⟩
    · exact Or.inr (Or.inl ⟨by simp only [bPhase, h0, hpc] <;> rfl, hpc, h0⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk] <;> rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk] <;> rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk] <;> rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk] <;> rfl⟩))))

/-- Context `0` is in domain `0` at every index of every execution of `p0`: no switch and no
    spawn occurs, and its starting domain is `0`. -/
theorem domainAt_zero_of_execsB {h : Hw} (hrows : M0.rowsHold p0 h) {z : Execution}
    (hz : M0.execsB p0 h z) : ∀ i d, z.DomainAt 0 i d → d = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdomains, -⟩ := p0_declAt
  have hdom0 : z.domain0 = M0.initDom p0 := hz.1.2.1
  have hform : ∀ i e, z.event i = some e → BEventForm e := b_class hrows hz
  intro i d hd
  rcases hd with ⟨s, _shp, -, hs, -⟩ | ⟨-, hstart⟩
  · rcases hform s _ hs with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · rcases hform s _ hs with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
    · rw [hdom0] at hdom
      show d = 0
      rw [← hdom]
      simp only [CodeModel.initDom]
      exact hdomains 0

/-- Timing-cell states before an index depend only on the events there: two executions agreeing
    below `N` have the same `uarchAt` at every index up to `N`. -/
theorem uarchAt_eq_of_event_eq {z z' : Execution} {N : Nat}
    (h : ∀ i, i < N → z.event i = z'.event i) :
    ∀ j, j ≤ N → ∀ cell, z.uarchAt j cell = z'.uarchAt j cell := by
  have key : ∀ (l : List Nat) (w : Nat) (cell : Nat), (∀ k ∈ l, z.event k = z'.event k) →
      l.foldl (fun w i => ((z.event i).bind Ev.setsCell).elim w
          fun p => if p.1 = cell then p.2 else w) w =
        l.foldl (fun w i => ((z'.event i).bind Ev.setsCell).elim w
          fun p => if p.1 = cell then p.2 else w) w := by
    intro l
    induction l with
    | nil =>
        intro w cell _
        rfl
    | cons a l ih =>
        intro w cell hmem
        have ha : z.event a = z'.event a := hmem a List.mem_cons_self
        have hl : ∀ k ∈ l, z.event k = z'.event k :=
          fun k hk => hmem k (List.mem_cons_of_mem _ hk)
        simp only [List.foldl_cons]
        rw [ha]
        exact ih _ cell hl
  intro j hj cell
  simp only [Execution.uarchAt]
  exact key (List.range j) 0 cell
    (fun k hk => h k (by have hk2 := List.mem_range.mp hk; omega))

/-- The event indices of an execution's context list increase along the list. -/
theorem eventsOf_pairwise_lt {z : Execution} (hwf : z.WellFormed) {evs : List (Nat × Ev)}
    (h : z.EventsOf 0 evs) : evs.Pairwise (fun p q => p.1 < q.1) := by
  apply List.Pairwise.imp_of_mem _ h.2.2
  intro a b _ _ hab
  exact hwf.hbForward _ _ hab

/-- A pairwise-increasing list whose least index bound is attained at `(i, e)` starts with it. -/
theorem pairwise_head_eq {evs : List (Nat × Ev)} {i e}
    (hpair : evs.Pairwise (fun p q => p.1 < q.1)) (hmem : (i, e) ∈ evs)
    (hmin : ∀ q ∈ evs, i ≤ q.1) : ∃ rest, evs = (i, e) :: rest := by
  cases evs with
  | nil => cases hmem
  | cons q rest =>
      rw [List.pairwise_cons] at hpair
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · exact ⟨rest, by rw [← heq]⟩
      · have hlt : q.1 < i := hpair.1 (i, e) hmem
        have hle : i ≤ q.1 := hmin q List.mem_cons_self
        omega

/-- The address a send or jump touches is zero. -/
theorem touchAddr_p0 (t : TCtl) {ins : Instr}
    (h : ins = .send 0 0 0 0 false none ∨ ins = .jump 3) : t.touchAddr ins = 0 := by
  rcases h with rfl | rfl <;> rfl

/-- A send or jump names no cell base. -/
theorem cellBases_p0 (t : TCtl) {ins : Instr}
    (h : ins = .send 0 0 0 0 false none ∨ ins = .jump 3) : t.cellBases ins = [] := by
  rcases h with rfl | rfl <;> rfl

/-- A send or jump takes no answer payload. -/
theorem takenPayload_p0 (t' : TCtl) {ins : Instr}
    (h : ins = .send 0 0 0 0 false none ∨ ins = .jump 3) : t'.takenPayload ins = 0 := by
  rcases h with rfl | rfl <;> rfl

/-- Two all-zero controls at one address show the same view of a send or jump. -/
theorem view_eq_of_reg_zero {t t2 : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (hins : ins = .send 0 0 0 0 false none ∨ ins = .jump 3) :
    t.view ins = t2.view ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  simp only [TCtl.view, hpc, hf1, hf2, touchAddr_p0 _ hins, cellBases_p0 _ hins]

/-- Two all-zero control steps of a send or jump show the same touch. -/
theorem touchOf_eq_of_reg_zero {t t2 t' t2' : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (hpc' : t'.pc = t2'.pc) (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (h1' : ∀ r, t'.reg r = 0) (h2' : ∀ r, t2'.reg r = 0)
    (hins : ins = .send 0 0 0 0 false none ∨ ins = .jump 3) :
    t.touchOf t' ins = t2.touchOf t2' ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  have hf1' : t'.reg = fun _ => 0 := funext h1'
  have hf2' : t2'.reg = fun _ => 0 := funext h2'
  simp only [TCtl.touchOf, hpc, hpc', hf1, hf2, hf1', hf2', touchAddr_p0 _ hins,
    cellBases_p0 _ hins, takenPayload_p0 _ hins]

/-- The starting control keeps the strengthened invariant: it owes nothing. -/
theorem bInvD_init (hw : Hw) (c : Ctx) : BInvD hw (TCtl.init (M0.code p0) c) := by
  refine ⟨bInv_init c, ?_⟩
  intro p hp
  cases hp

/-- Ticking an owed instruction keeps the strengthened invariant. -/
theorem bInvD_tick {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    BInvD hw { t with owed := some { p with ticked := true } } := by
  obtain ⟨hB, hpin⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, howed⟩ := hB
  have hpinp := hpin p h0
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = .send 0 0 0 0 false none := by
      rw [← hpp]
      exact hins
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inr (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl, hins', rfl, hpc⟩))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact ⟨hpinp.1, hpinp.2.1, hpinp.2.2⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = .jump 3 := by
      rw [← hpp]
      exact hins
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨{ p with ticked := true }, rfl, hins', rfl, hpc⟩)))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact ⟨hpinp.1, hpinp.2.1, hpinp.2.2⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb

/-- Touching a ticked instruction keeps the strengthened invariant: nothing is owed. -/
theorem bInvD_touch {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    BInvD hw { t with owed := none } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, howed⟩ := hB
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    rw [htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inl ⟨rfl, Or.inr hpc⟩
    · intro p' hp'
      cases hp'
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    rw [htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inl ⟨rfl, Or.inl hpc⟩
    · intro p' hp'
      cases hp'

/-- Emitting the send from an invariant control at `0` leaves the strengthened invariant,
    with the send's view and touch from the all-zero control. -/
theorem bInvD_emit_send {hw : Hw} {t : TCtl} (ht : BInvD hw t) (hpc : t.pc = 3)
    {dm w : Nat} (hdm : dm = 0) :
    BInvD hw { t.next with owed := some (⟨.send 0 0 0 0 false none,
      t.view (.send 0 0 0 0 false none),
      t.touchOf t.next (.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩ : Pending) } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext h1
  have hpcnext : t.next.pc = 4 := by
    show t.pc + 1 = 4
    rw [hpc]
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
  · exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩)
  · intro p' hp'
    have hpe : p' = ⟨.send 0 0 0 0 false none, t.view (.send 0 0 0 0 false none),
        t.touchOf t.next (.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_⟩
    · intro _
      constructor
      · simp only [TCtl.view, hpc, hfreg, touchAddr_p0 _ (Or.inl rfl),
          cellBases_p0 _ (Or.inl rfl)]
      · have hfregnext : t.next.reg = fun _ => 0 := funext h1
        simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfregnext, touchAddr_p0 _ (Or.inl rfl),
          cellBases_p0 _ (Or.inl rfl), takenPayload_p0 _ (Or.inl rfl)]
    · intro hins
      cases hins

/-- The silent jump from an invariant control at `1` leaves the strengthened invariant, with
    the jump's view and touch from the all-zero control. -/
theorem bInvD_silent_jump {hw : Hw} {t : TCtl} (ht : BInvD hw t) (hpc : t.pc = 4)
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
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_⟩
    · intro hins
      cases hins
    · intro _
      constructor
      · simp only [TCtl.view, hpc, hfreg, touchAddr_p0 _ (Or.inr rfl),
          cellBases_p0 _ (Or.inr rfl)]
      · have hfreg' : ({ t with pc := 3 } : TCtl).reg = fun _ => 0 := funext h1
        simp only [TCtl.touchOf, hpc, hfreg, hfreg', touchAddr_p0 _ (Or.inr rfl),
          cellBases_p0 _ (Or.inr rfl), takenPayload_p0 _ (Or.inr rfl)]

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
    (h : bPhase t = 1) : t.pc = 4 := by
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

/-- A touch of `p0` shows in its pick only as a mark of its context. -/
theorem pickB_touch_p0 {ℓ : Nat} {z : Execution} {cell w : Nat} :
    pickB (M0.decl p0) ℓ z (.touch 0 cell w) =
      .mark 0 ((Ev.touch 0 cell w).ctorIdx + 1) := by
  show (if (M0.decl p0).outside 0 = true then Ev.touch 0 cell w
    else Ev.mark 0 ((Ev.touch 0 cell w).ctorIdx + 1)) = _
  rw [p0_declAt.1 0]
  rfl

end Gabbro.Core.Goal
