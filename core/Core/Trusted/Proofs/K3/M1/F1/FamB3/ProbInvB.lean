module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsB
public import Core.Trusted.Axiomatic.ProbB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Determinacy equipment for machine B at a family program (assignment K3-W1d, part 2;
  the `p0` equipment of `BP/DetB.lean` generalized over the head address and the send
  label and channel): the phase of a thread control in the send/jump cycle, a
  strengthening of `f1BInv` pinning the owed tick's view, touch and timing cell, the
  fixed starting domain, and the prefix-invariance of timing-cell states.
-/

/-- The phase of a family thread control in the cycle: before the send (`0`), after its
    touch at the jump (`1`), owing the send's tick (`2`) or touch (`3`), owing the jump's
    tick (`4`) or touch (`5`). -/
def bPhase (head : Nat) (t : TCtl) : Nat :=
  match t.owed with
  | none => if t.pc = head then 0 else 1
  | some p => if t.pc = head then (if p.ticked then 5 else 4) else (if p.ticked then 3 else 2)

/-- Two controls are phase-related when they stand in the same phase, or one stands after the
    send's touch (`1`) and the other has already taken the invisible silent jump step (`4`):
    the silent step has no event, so a derivation may take it before or after an answer. -/
def BRel (head : Nat) (t t2 : TCtl) : Prop :=
  bPhase head t = bPhase head t2 ∨ (bPhase head t = 1 ∧ bPhase head t2 = 4) ∨
    (bPhase head t = 4 ∧ bPhase head t2 = 1)

/-- The strengthened invariant: beyond `f1BInv`, an owed instruction's view and touch are
    those of its instruction from the all-zero control, and its timing cell is that of
    domain `0`. -/
def BInvD (head lbl ch : Nat) (hw : Hw) (t : TCtl) : Prop :=
  f1BInv head lbl ch t ∧ ∀ p, t.owed = some p →
    p.cell = hw.timingCell 0 ∧
    (p.ins = .send 0 0 lbl ch false none →
      p.view = ⟨head, fun _ => 0, 0, []⟩ ∧
        p.touch = ⟨head, head + 1, 0, fun _ => 0, fun _ => 0, [], 0⟩) ∧
    (p.ins = .jump head →
      p.view = ⟨head + 1, fun _ => 0, 0, []⟩ ∧
        p.touch = ⟨head + 1, head, 0, fun _ => 0, fun _ => 0, [], 0⟩)

/-- The six phases of a strengthened-invariant control, with their addresses and owed shapes. -/
theorem bInvD_phase {head lbl ch : Nat} {hw : Hw} {t : TCtl}
    (ht : BInvD head lbl ch hw t) :
    (bPhase head t = 0 ∧ t.pc = head ∧ t.owed = none) ∨
    (bPhase head t = 1 ∧ t.pc = head + 1 ∧ t.owed = none) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 0 lbl ch false none ∧ p.ticked = false ∧
      t.pc = head + 1 ∧ bPhase head t = 2) ∨
    (∃ p, t.owed = some p ∧ p.ins = .send 0 0 lbl ch false none ∧ p.ticked = true ∧
      t.pc = head + 1 ∧ bPhase head t = 3) ∨
    (∃ p, t.owed = some p ∧ p.ins = .jump head ∧ p.ticked = false ∧ t.pc = head ∧
      bPhase head t = 4) ∨
    ∃ p, t.owed = some p ∧ p.ins = .jump head ∧ p.ticked = true ∧ t.pc = head ∧
      bPhase head t = 5 := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, howed⟩, -⟩ := ht
  rcases howed with ⟨h0, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩ |
    ⟨p, h0, hins, htk, hpc⟩ | ⟨p, h0, hins, htk, hpc⟩
  · rcases hpc with hpc | hpc
    · exact Or.inl ⟨by simp only [bPhase, h0, hpc, ↓reduceIte], hpc, h0⟩
    · exact Or.inr (Or.inl ⟨by simp only [bPhase, h0, hpc,
        show ¬ (head + 1 = head) by omega, ↓reduceIte], hpc, h0⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk, show ¬ (head + 1 = head) by omega, ↓reduceIte,
        Bool.false_eq_true]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk, show ¬ (head + 1 = head) by omega, ↓reduceIte]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk, ↓reduceIte, Bool.false_eq_true]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, h0, hins, htk, hpc,
      by simp only [bPhase, h0, hpc, htk, ↓reduceIte]⟩))))

/-- Context `0` is in domain `0` at every index of every execution of a family program:
    no switch and no spawn occurs, and its starting domain is `0`. -/
theorem domainAt_zero_of_execsB {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    (hdom0init : ∀ c, M.initDom p c = 0) {z : Execution}
    (hz : M.execsB p h z) : ∀ i d, z.DomainAt 0 i d → d = 0 := by
  have hdom0 : z.domain0 = M.initDom p := hz.1.2.1
  have hform : ∀ i e, z.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hz
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
  · rcases hform s _ hs with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
      cases heq
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · rcases hform s _ hs with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;>
        cases heq
    · rw [hdom0] at hdom
      show d = 0
      rw [← hdom]
      exact hdom0init 0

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
theorem touchAddr_f1 {head lbl ch : Nat} (t : TCtl) {ins : Instr}
    (h : ins = .send 0 0 lbl ch false none ∨ ins = .jump head) : t.touchAddr ins = 0 := by
  rcases h with rfl | rfl <;> rfl

/-- A send or jump names no cell base. -/
theorem cellBases_f1 {head lbl ch : Nat} (t : TCtl) {ins : Instr}
    (h : ins = .send 0 0 lbl ch false none ∨ ins = .jump head) : t.cellBases ins = [] := by
  rcases h with rfl | rfl <;> rfl

/-- A send or jump takes no answer payload. -/
theorem takenPayload_f1 {head lbl ch : Nat} (t' : TCtl) {ins : Instr}
    (h : ins = .send 0 0 lbl ch false none ∨ ins = .jump head) : t'.takenPayload ins = 0 := by
  rcases h with rfl | rfl <;> rfl

/-- Two all-zero controls at one address show the same view of a send or jump. -/
theorem view_eq_of_reg_zero {head lbl ch : Nat} {t t2 : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (hins : ins = .send 0 0 lbl ch false none ∨ ins = .jump head) :
    t.view ins = t2.view ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  have ha1 : t.touchAddr ins = 0 := touchAddr_f1 t hins
  have ha2 : t2.touchAddr ins = 0 := touchAddr_f1 t2 hins
  have hc1 : t.cellBases ins = [] := cellBases_f1 t hins
  have hc2 : t2.cellBases ins = [] := cellBases_f1 t2 hins
  simp only [TCtl.view, hpc, hf1, hf2, ha1, ha2, hc1, hc2]

/-- Two all-zero control steps of a send or jump show the same touch. -/
theorem touchOf_eq_of_reg_zero {head lbl ch : Nat} {t t2 t' t2' : TCtl} {ins : Instr} (hpc : t.pc = t2.pc)
    (hpc' : t'.pc = t2'.pc) (h1 : ∀ r, t.reg r = 0) (h2 : ∀ r, t2.reg r = 0)
    (h1' : ∀ r, t'.reg r = 0) (h2' : ∀ r, t2'.reg r = 0)
    (hins : ins = .send 0 0 lbl ch false none ∨ ins = .jump head) :
    t.touchOf t' ins = t2.touchOf t2' ins := by
  have hf1 : t.reg = fun _ => 0 := funext h1
  have hf2 : t2.reg = fun _ => 0 := funext h2
  have hf1' : t'.reg = fun _ => 0 := funext h1'
  have hf2' : t2'.reg = fun _ => 0 := funext h2'
  have ha1 : t.touchAddr ins = 0 := touchAddr_f1 t hins
  have ha2 : t2.touchAddr ins = 0 := touchAddr_f1 t2 hins
  have hc1 : t.cellBases ins = [] := cellBases_f1 t hins
  have hc2 : t2.cellBases ins = [] := cellBases_f1 t2 hins
  have hp1 : t'.takenPayload ins = 0 := takenPayload_f1 t' hins
  have hp2 : t2'.takenPayload ins = 0 := takenPayload_f1 t2' hins
  simp only [TCtl.touchOf, hpc, hpc', hf1, hf2, hf1', hf2', ha1, ha2, hc1, hc2, hp1, hp2]

/-- The starting control keeps the strengthened invariant: it owes nothing. -/
theorem bInvD_init {C : Code} {head lbl ch : Nat}
    (hentry : ∀ c, C.entry c = head) (hw : Hw) (c : Ctx) :
    BInvD head lbl ch hw (TCtl.init C c) := by
  refine ⟨f1BInv_init hentry c, ?_⟩
  intro p hp
  cases hp

/-- Closing branches that join at a point keeps the family invariant. -/
theorem f1BInv_atJoin {head lbl ch : Nat} {t : TCtl} (ht : f1BInv head lbl ch t)
    (j : Nat → Option Nat) : f1BInv head lbl ch (t.atJoin j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ht
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
  simp only [TCtl.atJoin, h8, List.filter_nil]

/-- Ticking an owed instruction keeps the strengthened invariant. -/
theorem bInvD_tick {head lbl ch : Nat} {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD head lbl ch hw t)
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    BInvD head lbl ch hw { t with owed := some { p with ticked := true } } := by
  obtain ⟨hB, hpin⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, howed⟩ := hB
  have hpinp := hpin p h0
  rcases howed with ⟨hn, -⟩ | ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩ |
    ⟨p0, h0b, hins, -, hpc⟩ | ⟨p0, h0b, -, htkb, -⟩
  · rw [h0] at hn
    cases hn
  · have hpp : p0 = p := Option.some.inj (h0b.symm.trans h0)
    have hins' : p.ins = .send 0 0 lbl ch false none := by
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
    have hins' : p.ins = .jump head := by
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
theorem bInvD_touch {head lbl ch : Nat} {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD head lbl ch hw t)
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    BInvD head lbl ch hw { t with owed := none } := by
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
theorem bInvD_emit_send {head lbl ch : Nat} {hw : Hw} {t : TCtl} (ht : BInvD head lbl ch hw t) (hpc : t.pc = head)
    {dm w : Nat} (hdm : dm = 0) :
    BInvD head lbl ch hw { t.next with owed := some (⟨.send 0 0 lbl ch false none,
      t.view (.send 0 0 lbl ch false none),
      t.touchOf t.next (.send 0 0 lbl ch false none), hw.timingCell dm, w, false⟩ : Pending) } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext h1
  have hpcnext : t.next.pc = head + 1 := by
    show t.pc + 1 = head + 1
    rw [hpc]
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
  · exact Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpcnext⟩)
  · intro p' hp'
    have hpe : p' = ⟨.send 0 0 lbl ch false none, t.view (.send 0 0 lbl ch false none),
        t.touchOf t.next (.send 0 0 lbl ch false none), hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_⟩
    · intro _
      constructor
      · have htaddr : t.touchAddr (.send 0 0 lbl ch false none) = 0 :=
          touchAddr_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inl rfl)
        have hcell : t.cellBases (.send 0 0 lbl ch false none) = [] :=
          cellBases_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inl rfl)
        simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
      · have hfregnext : t.next.reg = fun _ => 0 := funext h1
        have htaddr : t.touchAddr (.send 0 0 lbl ch false none) = 0 :=
          touchAddr_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inl rfl)
        have hcell : t.cellBases (.send 0 0 lbl ch false none) = [] :=
          cellBases_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inl rfl)
        have htaken : t.next.takenPayload (.send 0 0 lbl ch false none) = 0 :=
          takenPayload_f1 (head := head) (lbl := lbl) (ch := ch) t.next (Or.inl rfl)
        simp only [TCtl.touchOf, hpc, hpcnext, hfreg, hfregnext, htaddr, hcell, htaken]
    · intro hins
      cases hins

/-- The silent jump from an invariant control at `1` leaves the strengthened invariant, with
    the jump's view and touch from the all-zero control. -/
theorem bInvD_silent_jump {head lbl ch : Nat} {hw : Hw} {t : TCtl} (ht : BInvD head lbl ch hw t) (hpc : t.pc = head + 1)
    {dm w : Nat} (hdm : dm = 0) :
    BInvD head lbl ch hw { { t with pc := head } with owed := some (⟨.jump head, t.view (.jump head),
      t.touchOf { t with pc := head } (.jump head),
      hw.timingCell dm, w, false⟩ : Pending) } := by
  obtain ⟨hB, -⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hB
  have hfreg : t.reg = fun _ => 0 := funext h1
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))
  · intro p' hp'
    have hpe : p' = ⟨.jump head, t.view (.jump head), t.touchOf { t with pc := head } (.jump head),
        hw.timingCell dm, w, false⟩ :=
      (Option.some.inj hp').symm
    subst hpe
    refine ⟨congrArg hw.timingCell hdm, ?_, ?_⟩
    · intro hins
      cases hins
    · intro _
      constructor
      · have htaddr : t.touchAddr (.jump head) = 0 := touchAddr_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inr rfl)
        have hcell : t.cellBases (.jump head) = [] := cellBases_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inr rfl)
        simp only [TCtl.view, hpc, hfreg, htaddr, hcell]
      · have hfreg' : ({ t with pc := head } : TCtl).reg = fun _ => 0 := funext h1
        have htaddr : t.touchAddr (.jump head) = 0 := touchAddr_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inr rfl)
        have hcell : t.cellBases (.jump head) = [] := cellBases_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inr rfl)
        have htaken : ({ t with pc := head } : TCtl).takenPayload (.jump head) = 0 :=
          takenPayload_f1 (head := head) (lbl := lbl) (ch := ch) _ (Or.inr rfl)
        simp only [TCtl.touchOf, htaken, htaddr, hcell]
        simp only [hpc, hfreg, hfreg']

/-- The send of a family program is a program event of context `0`. -/
theorem progCtx_f1_send {decl : Decl} {lbl ch : Nat} (hout : decl.outside 0 = false) :
    progCtx decl (.send 0 ⟨0, lbl, 0⟩ ch false none) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A tick of a family program is a program event of context `0`. -/
theorem progCtx_f1_tick {decl : Decl} (hout : decl.outside 0 = false) (d : Nat) (rd : Bool) :
    progCtx decl (.tick 0 d rd) = some 0 := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A touch is no program event. -/
theorem progCtx_f1_touch {decl : Decl} (hout : decl.outside 0 = false) (cell w : Nat) :
    progCtx decl (.touch 0 cell w) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A transient run is no program event. -/
theorem progCtx_f1_spec {decl : Decl} (hout : decl.outside 0 = false)
    (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) :
    progCtx decl (.spec 0 pc n cell w sc ds) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- An answer is no program event. -/
theorem progCtx_f1_recv {decl : Decl} (hout : decl.outside 0 = false) (m : Message) :
    progCtx decl (.recv 0 m) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A crash is no program event. -/
theorem progCtx_f1_crash {decl : Decl} (hout : decl.outside 0 = false) :
    progCtx decl .crash = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- Noise of the hardware is no program event. -/
theorem progCtx_f1_noise {decl : Decl} (hout : decl.outside 0 = false) (cell w : Nat) :
    progCtx decl (.noise cell w) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A write-back of the hardware is no program event. -/
theorem progCtx_f1_writeBack {decl : Decl} (hout : decl.outside 0 = false) (l : Nat) :
    progCtx decl (.writeBack l) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A drain of the hardware is no program event. -/
theorem progCtx_f1_drainDev {decl : Decl} (hout : decl.outside 0 = false) (l : Nat) :
    progCtx decl (.drainDev l) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A drain of the hardware is no program event. -/
theorem progCtx_f1_drainDev {decl : Decl} (hout : decl.outside 0 = false) (l : Nat) :
    progCtx decl (.drainDev l) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- A fault is no program event. -/
theorem progCtx_f1_fault {decl : Decl} (hout : decl.outside 0 = false) (l v : Nat) :
    progCtx decl (.fault l v) = none := by
  simp only [progCtx, programEv, Ev.ctx, hout] <;> rfl

/-- An answer whose label flows to the level shows in its pick. -/
theorem pickB_recv_of_flows {decl : Decl} {ℓ : Nat} {z : Execution} {c : Ctx}
    {m : Message} (h : Flows m.label ℓ) :
    pickB decl ℓ z (.recv c m) = .recv c m := by
  show (if Flows m.label ℓ then Ev.recv c m else Ev.recv c { m with payload := 0 }) =
    Ev.recv c m
  rw [if_pos h]

/-- An answer whose label does not flow shows in its pick with payload zeroed. -/
theorem pickB_recv_of_not_flows {decl : Decl} {ℓ : Nat} {z : Execution} {c : Ctx}
    {m : Message} (h : ¬ Flows m.label ℓ) :
    pickB decl ℓ z (.recv c m) = .recv c { m with payload := 0 } := by
  show (if Flows m.label ℓ then Ev.recv c m else Ev.recv c { m with payload := 0 }) =
    Ev.recv c { m with payload := 0 }
  rw [if_neg h]

/-- Phase `0` stands at the head address. -/
theorem pc_eq_head_of_bPhase_zero {head lbl ch : Nat} {hw : Hw} {t : TCtl}
    (ht : BInvD head lbl ch hw t) (h : bPhase head t = 0) : t.pc = head := by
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

/-- Phase `1` stands after the head address. -/
theorem pc_eq_head1_of_bPhase_one {head lbl ch : Nat} {hw : Hw} {t : TCtl}
    (ht : BInvD head lbl ch hw t) (h : bPhase head t = 1) : t.pc = head + 1 := by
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

/-- A touch shows in its pick only as a mark of its context. -/
theorem pickB_touch_f1 {decl : Decl} {ℓ : Nat} {z : Execution} {cell w : Nat}
    (hout : decl.outside 0 = false) :
    pickB decl ℓ z (.touch 0 cell w) =
      .mark 0 ((Ev.touch 0 cell w).ctorIdx + 1) := by
  show (if decl.outside 0 = true then Ev.touch 0 cell w
    else Ev.mark 0 ((Ev.touch 0 cell w).ctorIdx + 1)) = _
  rw [hout]
  rfl

end Gabbro.Core.Goal.M1.FamB3
