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

/-- The phase of a `p0` thread control in the cycle: before the write (`0`), owing the
    write's tick (`1`) or touch (`2`), after its touch at the send (`3`), owing the send's tick
    (`4`) or touch (`5`), after its touch at the jump (`6`), owing the jump's tick (`7`) or
    touch (`8`). -/
def bPhase (t : TCtl) : Nat :=
  match t.owed with
  | none => if t.pc = 3 then 0 else if t.pc = 4 then 3 else 6
  | some p =>
    match p.ins with
    | .const _ _ => if p.ticked then 2 else 1
    | _ => if t.pc = 3 then (if p.ticked then 8 else 7)
      else if p.ticked then 5 else 4

/-- Two controls are phase-related when they stand in the same phase, or one stands before an
    invisible silent step (`0` before the write, `6` before the jump) and the other has already
    taken it (`1` owing the write, `7` owing the jump): the silent step has no event, so a
    derivation may take it before or after an answer. -/
def BRel (t t2 : TCtl) : Prop :=
  bPhase t = bPhase t2 ∨ (bPhase t = 0 ∧ bPhase t2 = 1) ∨ (bPhase t = 1 ∧ bPhase t2 = 0) ∨
    (bPhase t = 6 ∧ bPhase t2 = 7) ∨ (bPhase t = 7 ∧ bPhase t2 = 6)

/-- The strengthened invariant: beyond `BInv`, an owed instruction's view and touch are those of
    its instruction from the all-zero control, and its timing cell is that of domain `0`. -/
def BInvD (hw : Hw) (t : TCtl) : Prop :=
  BInv t ∧ ∀ p, t.owed = some p →
    p.cell = hw.timingCell 0 ∧
    (p.ins = .send 0 0 0 0 false none →
      p.view = ⟨4, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨4, 5, 0, fun _ => 0, fun _ => 0, [], 0⟩) ∧
    (p.ins = .jump 3 →
      p.view = ⟨5, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨5, 3, 0, fun _ => 0, fun _ => 0, [], 0⟩) ∧
    (p.ins = .const 0 0 →
      p.view = ⟨3, fun _ => 0, 0, []⟩ ∧ p.touch = ⟨3, 4, 0, fun _ => 0, fun _ => 0, [], 0⟩)

/-- The six phases of a strengthened-invariant control, with their addresses and owed shapes. -/
theorem bInvD_phase {hw : Hw} {t : TCtl} (ht : BInvD hw t) :
    (bPhase t = 0 ∧ t.pc = 3 ∧ t.owed = none) ∨
    (∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧ p.ticked = false ∧ t.pc = 4 ∧
      bPhase t = 1) ∨
    (∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧ p.ticked = true ∧ t.pc = 4 ∧
      bPhase t = 2) ∨
    (bPhase t = 3 ∧ t.pc = 4 ∧ t.owed = none) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = false ∧
      t.pc = 5 ∧ bPhase t = 4) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧ p.ticked = true ∧
      t.pc = 5 ∧ bPhase t = 5) ∨
    (bPhase t = 6 ∧ t.pc = 5 ∧ t.owed = none) ∨
    (∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = false ∧ t.pc = 3 ∧
      bPhase t = 7) ∨
    ∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = true ∧ t.pc = 3 ∧
      bPhase t = 8 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, howed⟩, -⟩ := ht
  rcases howed with ⟨h0, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩
  · rcases hpc with hpc | hpc | hpc
    · exact Or.inl ⟨by simp only [bPhase, h0, hpc] <;> rfl, hpc, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [bPhase, h0, hpc] <;> rfl, hpc,
        h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by
        simp only [bPhase, h0, hpc] <;> rfl, hpc, h0⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hins, hpc, htk] <;> rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hins, hpc, htk] <;> rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk,
      hpc, by simp only [bPhase, h0, hins, hpc, htk] <;> rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, h0, hins, htk,
      hpc, by simp only [bPhase, h0, hins, hpc, htk] <;> rfl⟩)))))))
  · exact Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hins, hpc, htk] <;> rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hins, hpc, htk] <;> rfl⟩))

/-- Context `0` is in domain `0` at every index of every execution of `p0`: no switch and no
    spawn occurs, and its starting domain is `0`. -/
theorem domainAt_zero_of_execsB {h : Hw} (hrows : M0.rowsHold p0 h) {z : Execution}
    (hz : M0.execsB p0 h z) : ∀ i d, z.DomainAt 0 i d → d = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdomains, -⟩ := p0_declAt
  have hdom0 : z.domain0 = M0.initDom p0 := hz.1.2.1
  have hform : ∀ i e, z.event i = some e → BEventForm e := b_class hrows hz
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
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
    (h : ins = .send 0 0 0 0 false none ∨ ins = .jump 3 ∨ ins = .const 0 0) :
    t.touchAddr ins = 0 := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- A send or jump names no cell base. -/
theorem cellBases_p0 (t : TCtl) {ins : Instr}
    (h : ins = .send 0 0 0 0 false none ∨ ins = .jump 3 ∨ ins = .const 0 0) :
    t.cellBases ins = [] := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- A send or jump takes no answer payload. -/
theorem takenPayload_p0 (t' : TCtl) {ins : Instr}
    (h : ins = .send 0 0 0 0 false none ∨ ins = .jump 3 ∨ ins = .const 0 0) :
    t'.takenPayload ins = 0 := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Two all-zero controls at one address show the same view of a send or jump. -/
theorem view_eq_of_reg_zero {t t2 : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (hins : ins = .send 0 0 0 0 false none ∨ ins = .jump 3 ∨ ins = .const 0 0) :
    t.view ins = t2.view ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  simp only [TCtl.view, hpc, hf1, hf2, touchAddr_p0 _ hins, cellBases_p0 _ hins]

/-- Two all-zero control steps of a send or jump show the same touch. -/
theorem touchOf_eq_of_reg_zero {t t2 t' t2' : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (hpc' : t'.pc = t2'.pc) (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (h1' : ∀ r, t'.reg r = 0) (h2' : ∀ r, t2'.reg r = 0)
    (hins : ins = .send 0 0 0 0 false none ∨ ins = .jump 3 ∨ ins = .const 0 0) :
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
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ |
    ⟨p0, h0b, -, htkb, -⟩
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
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨{ p with ticked := true }, rfl, hins', rfl,
        hpc⟩))))
    · intro p' hp'
      have hpe : p' = { p with ticked := true } := (Option.some.inj hp').symm
      subst hpe
      exact ⟨hpinp.1, hpinp.2.1, hpinp.2.2⟩
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    rw [hpp, htk] at htkb
    cases htkb
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = .const 0 0 := by
      rw [← hpp]
      exact hins
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨{ p with ticked := true }, rfl,
        hins', rfl, hpc⟩)))))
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
    ⟨p0, h0b, -, htkb, -⟩ | ⟨p0, h0b, -, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, -, -, hpc⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    rw [htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr hpc)⟩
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
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    subst hpp
    rw [htk] at htkb
    cases htkb
  · refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩
    · intro p' hp'
      cases hp'

end Gabbro.Core.Goal
