module

public import Core.Trusted.Proofs.AB.Several.Next.Twin
public import Core.Trusted.Proofs.AB.Several.Beside.Grow

/-
  What a context of an execution of B can do next from its control (`Execution.AddsFor`), where a run of A stands beside
  the execution (`Standing.adds`): pay the tick or the touch it owes, or run its next instruction. Only a wait asks for
  something, and it asks B for what it asks A.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- What A, standing at `s`, grants the context `c` where it does the event: a ticket is drawn once, a lock is taken by
    the one whose turn it is, a join waits for the end, and a cell that is freed is held by no outside party. -/
def Ev.Granted (outside : Ctx → Bool) (s : State) (c : Ctx) : Ev → Prop
  | .lockWait _ l => s.ticket c l = none
  | .lockAcquire _ l _ => s.locks l = none ∧ s.ticket c l = some (s.serving l)
  | .join _ c' => s.ended c' = true
  | .free _ h _ _ => ∀ c' cap, outside c' = true → cap ∈ s.held c' → cap.loc = h.base → cap.gen ≠ h.gen
  | _ => True

/-- The context `c` can follow the code from the control `t` at the end of `x` with the event `e`. -/
structure Execution.AddsFor (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (s : State) (c : Ctx)
    (t : TCtl) (e : Ev) : Prop where
  adds : e.AddsOf c
  takes : x.Takes e
  granted : e.Granted outside s c
  runs : Thread (x.snoc c e) code hw c t [(x.size, e)]

/-- The event is an access. -/
def Ev.isAccess : Ev → Bool
  | .access .. => true
  | _ => false

/-- An event that is no access takes no value. -/
theorem takes_other {x : Execution} {e : Ev} (h : e.isAccess = false) : x.Takes e := fun _ _ _ _ h1 => by
  subst h1
  cases h

/-- Every cell has a label at every index. -/
theorem cellLabel_exists (x : Execution) (i : Nat) (h : Handle) : ∃ lb, x.CellLabel i h lb := by
  by_cases h1 : ∃ lb a size owner kind purpose st, a < i ∧ x.Created a h.base size h.gen owner lb kind purpose ∧
      x.cellsAt i h.base = some (size, h.gen, st) ∧ st ≠ CellState.freed
  · obtain ⟨lb, h1⟩ := h1
    exact ⟨lb, .inl h1⟩
  · exact ⟨1 <<< 64, .inr ⟨fun a s o l k p st h => h1 ⟨l, a, s, o, k, p, st, h⟩, rfl⟩⟩

/-- The label of a cell at the end is its label in an execution that goes on. -/
theorem Peers.cellLabel_end {x y : Execution} {n : Nat} (T : Peers x y n) {h : Handle} {lb : Nat}
    (H : x.CellLabel n h lb) : y.CellLabel n h lb := by
  rcases H with ⟨a, s, o, k, p, st, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · exact .inl ⟨a, s, o, k, p, st, h1, T.created h1 h2, (congrFun (T.cellsAt (Nat.le_refl _)) _).trans h3, h4⟩
  · exact .inr ⟨fun a s o l k p st ⟨g1, g2, g3, g4⟩ => h1 a s o l k p st
      ⟨g1, T.symm.created g1 g2, (congrFun (T.symm.cellsAt (Nat.le_refl _)) _).trans g3, g4⟩, h2⟩

/-- An update of a word is an event that sets it. -/
theorem updates_sets {x : Execution} (hP : ∀ i e, x.event i = some e → e.Shared) {u l : Nat} (h : x.Updates u l) :
    ∃ e v, x.event u = some e ∧ e.Sets l v := by
  rcases h with (⟨_, _, _, _, he, h1, h2⟩ | ⟨_, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩ | ⟨_, _, he, -⟩) |
    (⟨_, _, _, _, _, _, _, _, _, _, _, he, h1, h2, -⟩ | ⟨_, _, he, -⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, he, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, he, -⟩ | ⟨_, he⟩
  · exact ⟨_, _, he, h1, h2, rfl⟩
  · exact (hP _ _ he).elim
  · exact (hP _ _ he).elim
  · exact (hP _ _ he).elim
  · exact ⟨_, 0, he, ⟨h1, h2⟩, rfl⟩
  · exact (hP _ _ he).elim
  · exact (hP _ _ he).elim
  · exact (hP _ _ he).elim
  · exact (hP _ _ he).elim

/-- The last write of a settled word is what a load at the end of the execution finds. -/
theorem Execution.Last.source {x : Execution} (hx : x.WellFormed) (hP : ∀ i e, x.event i = some e → e.Shared)
    (hd : x.durRegion = none) {l v : Nat} (h : x.Last x.size l v) (hs : x.Settled x.size l)
    (ha : ∃ a e u, x.event a = some e ∧ e.Sets l u) : ∃ w, w < x.size ∧
      (∀ k, w < k → k < x.size → ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∧
      (∀ u, u < x.size → x.Updates u l → ¬ Hb x w u) ∧
      ((∃ h e a d, x.event w = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = l ∧ v = e.value) ∨
        (x.Zeroes w l ∧ v = 0)) ∧ x.UpdateValue w l v := by
  rcases h with ⟨w, e, h1, h2, h3, h4⟩ | ⟨-, h1⟩
  swap
  · obtain ⟨a, e, u, h2, h3⟩ := ha
    exact absurd h3 (h1 a e u (hx.lt h2) h2)
  refine ⟨w, h1, fun k h5 h6 h7 => ?_, fun u h5 h6 h7 => ?_, ?_⟩
  · rcases h7 with h7 | h7
    · obtain ⟨a, e', h8, h9, h10, h11⟩ := hs k _ (Nat.zero_le _) h6 h7 trivial
      cases e' <;> first | exact h11.elim | exact h4 a _ 0 (Nat.lt_trans h5 h8) h9 h10 ⟨h11, rfl⟩
    · exact hP _ _ h7
  · obtain ⟨e', v', h8, h9⟩ := updates_sets hP h6
    exact h4 u e' v' (hx.hbForward _ _ h7) h5 h8 h9
  · cases e with
    | access =>
      obtain ⟨g1, g2, g3⟩ := h3
      exact ⟨.inl ⟨_, _, _, _, h2, g1, g2, g3.symm⟩, .inl ⟨_, _, _, _, h2, g3⟩⟩
    | alloc =>
      obtain ⟨⟨g1, g2⟩, g3⟩ := h3
      refine ⟨.inr ⟨.inl ⟨_, _, _, _, _, _, _, _, _, _, _, h2, g1, g2, ?_⟩, g3⟩,
        .inr (.inl ⟨.inl ⟨_, _, _, _, _, _, _, _, _, _, _, h2⟩, g3⟩)⟩
      rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h5, -⟩
      rw [hd] at h5
      cases h5
    | _ => exact h3.elim

variable {x : Execution} {hw : Hw} {code : Code} {t t' : TCtl} {ins : Instr} {c : Ctx} {s : State}
  {outside : Ctx → Bool}

/-- How long an instruction of the context `c` takes at the end of the execution. -/
def Execution.lasting (x : Execution) (hw : Hw) (c : Ctx) (t : TCtl) (ins : Instr) : Nat :=
  hw.dur ins (x.uarchAt x.size (hw.timingCell (x.domain0 c))) (t.view x x.size ins)

section

variable (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
include hx hh

/-- The context pays its tick, or its touch. -/
theorem adds_owed {p : Pending} (h : t.owed = some p) : ∃ e, x.AddsFor code hw outside s c t e := by
  cases ht : p.ticked with
  | false =>
    exact ⟨.tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival, rfl, takes_other rfl, trivial, .tick h ht (.done _)⟩
  | true =>
    refine ⟨.touch c p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch), rfl, takes_other rfl, trivial, ?_⟩
    have B := snoc_below (c := c) (e := .touch c p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch)) hx hh
    have := Thread.touch (x := x.snoc c (.touch c p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch)))
      (code := code) (hw := hw) (c := c) (i := x.size) h ht (.done _)
    rwa [B.uarchAt (Nat.le_refl _)] at this

variable (hP : ∀ i e, x.event i = some e → e.Shared)
  (hd : ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c')
include hP hd

/-- The context runs an instruction without an event up to its tick. -/
theorem adds_ticks (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (h3 : ∀ d r, Silent (x.snoc c (.tick c d r)) hw.hash c x.size (t.atJoin code.joinAt) ins t') :
    ∃ e, x.AddsFor code hw outside s c t e := by
  let w := x.uarchAt x.size (hw.timingCell (x.domain0 c))
  refine ⟨.tick c (hw.dur ins w (t.view x x.size ins)) ins.readsArrival, rfl, takes_other rfl, trivial, ?_⟩
  have h4 := h3 (hw.dur ins w (t.view x x.size ins)) ins.readsArrival
  have T := snoc_peers (e := .tick c (hw.dur ins w (t.view x x.size ins)) ins.readsArrival) hx hh rfl hP
    (takes_other rfl) hd
  have hv := T.view t (Nat.le_refl _) ins
  have hu : _ = w := T.uarchAt (Nat.le_refl _) (hw.timingCell (x.domain0 c))
  revert T hv hu h4
  generalize hz : x.snoc c (.tick c (hw.dur ins w (t.view x x.size ins)) ins.readsArrival) = z
  intro h4 T hv hu
  refine .silent (x.domain0 c) w h1 h2 h4 ((domain_home T.wy T.py T.hy).mpr (by rw [T.domain0])) hu
    (fun _ j _ _ _ _ _ _ _ h => by rw [← hz] at h; cases h) ?_
  rw [← hv]
  exact .tick (p := ⟨ins, t.view z x.size ins, _, _, w, false⟩) rfl rfl (.done _)

/-- The context runs an instruction with its event. -/
theorem adds_does {e : Ev} (h1 : t.owed = none) (h2 : code.instr t.pc = some ins) (ha : e.AddsOf c) (ht : x.Takes e)
    (hg : e.Granted outside s c)
    (h3 : (x.snoc c e).DomainAt c x.size (x.domain0 c) →
      Emits (x.snoc c e) hw (x.lasting hw c t) c x.size (t.atJoin code.joinAt) ins e t') :
    x.AddsFor code hw outside s c t e := by
  have T := snoc_peers hx hh ha hP ht hd
  have hD : (x.snoc c e).DomainAt c x.size (x.domain0 c) := (domain_home T.wy T.py T.hy).mpr rfl
  refine ⟨ha, ht, hg, .emit (t' := t') (x.domain0 c) (x.uarchAt x.size (hw.timingCell (x.domain0 c))) h1 h2 ?_ hD
    (T.uarchAt (Nat.le_refl _) _) (.done _)⟩
  rw [show (fun ins' => hw.dur ins' (x.uarchAt x.size (hw.timingCell (x.domain0 c)))
    (t.view (x.snoc c e) x.size ins')) = x.lasting hw c t from
    funext fun ins' => by rw [T.view t (Nat.le_refl _) ins']; rfl]
  exact h3 hD

/-- The context stops. -/
theorem adds_halts (h1 : t.owed = none) (h2 : code.instr t.pc = some .stop) :
    ∃ e, x.AddsFor code hw outside s c t e := by
  refine ⟨.endCtx c (t.atJoin code.joinAt).ctlLab, rfl, takes_other rfl, trivial, ?_⟩
  have T := snoc_peers (e := .endCtx c (t.atJoin code.joinAt).ctlLab) hx hh rfl hP (takes_other rfl) hd
  exact .stop (x.domain0 c) h1 h2 ((domain_home T.wy T.py T.hy).mpr rfl)
    ⟨List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩

omit hh hP hd in
/-- The newest answer of the context to the question `q` since the last crash, or none. -/
theorem newest_answer (c q : Nat) : (∃ i m, i < x.size ∧ x.event i = some (.recv c m) ∧ m.qid = q ∧
    (∀ k, i < k → k < x.size → ¬ x.Down k) ∧ ∀ i' m', x.event i' = some (.recv c m') → m'.qid = q →
      (∀ k, i' < k → k < x.size → ¬ x.Down k) → i' ≤ i) ∨
    ∀ i m, x.event i = some (.recv c m) → m.qid = q → ∃ k, i < k ∧ k < x.size ∧ x.Down k := by
  classical
  have main : ∀ n, (∃ i m, i < n ∧ x.event i = some (.recv c m) ∧ m.qid = q ∧
      (∀ k, i < k → k < x.size → ¬ x.Down k) ∧ ∀ i' m', i' < n → x.event i' = some (.recv c m') → m'.qid = q →
        (∀ k, i' < k → k < x.size → ¬ x.Down k) → i' ≤ i) ∨
      ∀ i m, i < n → x.event i = some (.recv c m) → m.qid = q → ¬ ∀ k, i < k → k < x.size → ¬ x.Down k := by
    intro n
    induction n with
    | zero => exact .inr fun i _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      by_cases h : ∃ m, x.event n = some (.recv c m) ∧ m.qid = q ∧ ∀ k, n < k → k < x.size → ¬ x.Down k
      · obtain ⟨m, h1, h2, h3⟩ := h
        exact .inl ⟨n, m, Nat.lt_succ_self _, h1, h2, h3, fun i' _ h _ _ _ => Nat.le_of_lt_succ h⟩
      · rcases ih with ⟨i, m, h1, h2, h3, h4, h5⟩ | h1
        · refine .inl ⟨i, m, Nat.lt_succ_of_lt h1, h2, h3, h4, fun i' m' h6 h7 h8 h9 => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h6 with h6 | rfl
          · exact h5 i' m' h6 h7 h8 h9
          · exact absurd ⟨m', h7, h8, h9⟩ h
        · refine .inr fun i m h6 h7 h8 h9 => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp h6 with h6 | rfl
          · exact h1 i m h6 h7 h8 h9
          · exact h ⟨m, h7, h8, h9⟩
  rcases main x.size with ⟨i, m, h1, h2, h3, h4, h5⟩ | h
  · exact .inl ⟨i, m, h1, h2, h3, h4, fun i' m' h6 => h5 i' m' (hx.lt h6) h6⟩
  · refine .inr fun i m h1 h2 => ?_
    obtain ⟨k, h3⟩ := Classical.not_forall.mp (h i m (hx.lt h1) h1 h2)
    obtain ⟨h4, h3⟩ := Classical.not_imp.mp h3
    obtain ⟨h5, h3⟩ := Classical.not_imp.mp h3
    exact ⟨k, h4, h5, Classical.not_not.mp h3⟩

/-- A take at the end of the execution finds the newest answer. -/
theorem takes_newest (hf : Nat → Nat → Nat) (m q : Reg) (t : TCtl) : ∃ t', ∀ d r,
    Silent (x.snoc c (.tick c d r)) hf c x.size t (.take m q) t' := by
  have twin : ∀ {d r}, Peers x (x.snoc c (.tick c d r)) x.size := fun {d r} =>
    snoc_peers (e := .tick c d r) hx hh rfl hP (takes_other rfl) hd
  have tick : ∀ {d r}, AtTick (x.snoc c (.tick c d r)) c x.size := fun m h => by
    rw [snoc_last] at h; cases h
  have between : ∀ {d r i}, (x.snoc c (.tick c d r)).CrashBetween i x.size ↔ ∃ k, i < k ∧ k < x.size ∧ x.Down k := by
    intro d r i
    have T := twin (d := d) (r := r)
    rw [T.wy.crash_iff (snoc_last (c := c) (e := .tick c d r))]
    exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, h2, h3, T.symm.crash h3 h1⟩, fun ⟨k, h1, h2, h3⟩ => ⟨k, T.crash h2 h3, h1, h2⟩⟩
  have old : ∀ {d r i m}, (x.snoc c (.tick c d r)).event i = some (.recv c m) → x.event i = some (.recv c m) := by
    intro d r i m h
    rcases snoc_cases hx h with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · cases h
  have opens : ∀ {d r}, (x.snoc c (.tick c d r)).OpenAsk x.size c (t.reg q) ↔ x.OpenAsk x.size c (t.reg q) :=
    fun {d r} => (twin (d := d) (r := r)).openAsk (Nat.le_refl _)
  by_cases hq : x.OpenAsk x.size c (t.reg q)
  · exact ⟨_, fun d r => .takeNone m q (.inl (opens.mpr hq)) tick⟩
  rcases newest_answer hx c (t.reg q) with ⟨i, msg, h1, h2, h3, h4, h5⟩ | h
  · refine ⟨{ t with
      msg := fun r => if r = m then some (i, msg) else t.msg r
      msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r
      pc := t.pc + 1 }, fun d r => ?_⟩
    have T := twin (d := d) (r := r)
    refine .take m q i msg (T.old h1 h2) h3 (T.wy.hbSame (T.old h1 h2) (snoc_last (c := c)) rfl rfl rfl h1)
      (fun h => ?_) (fun k msg' h6 h7 h8 h9 => ?_) (fun h => hq (opens.mp h)) tick
    · obtain ⟨k, h6, h7, h8⟩ := between.mp h
      exact h4 k h6 h7 h8
    · have h10 := h5 k msg' (old h6) h7 fun j h11 h12 h13 => h9 (between.mpr ⟨j, h11, h12, h13⟩)
      rcases Nat.lt_or_eq_of_le h10 with h10 | h10
      · exact .inr (T.wy.hbSame h6 (T.old h1 h2) rfl rfl rfl h10)
      · exact .inl h10
  · exact ⟨{ t with
      msg := fun r => if r = m then none else t.msg r
      msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r
      pc := t.pc + 1 }, fun d r => .takeNone m q (.inr fun k msg h1 h2 _ => between.mpr (h k msg (old h1) h2)) tick⟩

end

section

variable (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
  (hP : ∀ i e, x.event i = some e → e.Shared)
  (hd : ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c')
  (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
include hx hh hP hd h1 h2

/-- The context asks for a cell and gets none, where there is no pool of sizes. -/
theorem adds_alloc (hpool : hw.pool = none)
    (hi : (∃ k sz lb kd pu ly ex, ins = .alloc k sz lb kd pu ly ex) ∨
    (∃ k r sz lb kd pu ly ex, ins = .allocS k r sz lb kd pu ly ex) ∨ ∃ k r pg lb pu, ins = .allocP k r pg lb pu) :
    ∃ e, x.AddsFor code hw outside s c t e := by
  have does : ∀ {e : Ev} {t' : TCtl}, ((x.snoc c e).DomainAt c x.size (x.domain0 c) →
        Emits (x.snoc c e) hw (x.lasting hw c t) c x.size (t.atJoin code.joinAt) ins e t') →
      e.AddsOf c → x.Takes e → e.Granted outside s c →
      x.AddsFor code hw outside s c t e := fun h3 a b g => adds_does hx hh hP hd h1 h2 a b g h3
  rcases hi with ⟨k, sz, lb, kd, pu, ly, ex, rfl⟩ | ⟨k, r, sz, lb, kd, pu, ly, ex, rfl⟩ | ⟨k, r, pg, lb, pu, rfl⟩
  · exact ⟨_, does (fun h => .allocFail k sz lb kd pu ly ex _ h (Hw.refuses_none hpool)) rfl (takes_other rfl) trivial⟩
  · exact ⟨_, does (fun h => .allocSFail k r sz lb kd pu ly ex _ h (Hw.refuses_none hpool)) rfl (takes_other rfl)
      trivial⟩
  · exact ⟨_, does (fun h => .allocPFail k r pg lb pu _ h) rfl (takes_other rfl) trivial⟩

/-- The context gives a handle away or shares it. -/
theorem adds_gives {k q : Reg} (hi : ins = .grant k q none ∨ ins = .share k q) :
    ∃ e, x.AddsFor code hw outside s c t e := by
  let lb := joinLabel (joinLabel (x.createdLabelAt ((t.atJoin code.joinAt).cap k) x.size)
    ((t.atJoin code.joinAt).capLab k)) (t.atJoin code.joinAt).ctlLab
  rcases hi with rfl | rfl
  · let e : Ev := .grant c ((t.atJoin code.joinAt).reg q) ((t.atJoin code.joinAt).cap k) none lb
    have h3 := Emits.grant (x := x.snoc c e) (hw := hw) (dur := x.lasting hw c t) (c := c) (i := x.size)
      (t := t.atJoin code.joinAt) k q none none rfl
    rw [(snoc_below hx hh).createdLabelAt _ (Nat.le_refl _)] at h3
    exact ⟨e, adds_does hx hh hP hd h1 h2 ⟨rfl, rfl⟩ (takes_other rfl) trivial fun _ => h3⟩
  · let e : Ev := .share c ((t.atJoin code.joinAt).reg q) ((t.atJoin code.joinAt).cap k) lb
    have h3 := Emits.share (x := x.snoc c e) (hw := hw) (dur := x.lasting hw c t) (c := c) (i := x.size)
      (t := t.atJoin code.joinAt) k q
    rw [(snoc_below hx hh).createdLabelAt _ (Nat.le_refl _)] at h3
    exact ⟨e, adds_does hx hh hP hd h1 h2 rfl (takes_other rfl) trivial fun _ => h3⟩

/-- The instruction always runs, and does what it says. -/
def _root_.Gabbro.Core.Ref.Instr.Says : Instr → Prop
  | .spawn .. | .unlock _ | .send .. | .ask _ | .assert _ | .mark _ | .require _ => True
  | _ => False

/-- The context asks, tells, starts another one or leaves a lock. -/
theorem adds_says (hi : ins.Threaded) (hs : ins.Says) : ∃ e, x.AddsFor code hw outside s c t e := by
  have does : ∀ {e : Ev} {t' : TCtl}, ((x.snoc c e).DomainAt c x.size (x.domain0 c) →
        Emits (x.snoc c e) hw (x.lasting hw c t) c x.size (t.atJoin code.joinAt) ins e t') →
      e.AddsOf c → x.Takes e → e.Granted outside s c →
      x.AddsFor code hw outside s c t e := fun h3 a b g => adds_does hx hh hP hd h1 h2 a b g h3
  cases ins with
  | spawn st r d => exact ⟨_, does (fun _ => .spawnFail st r d) (by exact rfl)
      (takes_other rfl) (by exact trivial)⟩
  | unlock l => exact ⟨_, does (fun _ => .unlock l) (by exact rfl)
      (takes_other rfl) (by exact trivial)⟩
  | send q r lb ch rel au =>
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨_, does (fun _ => .send q r lb ch false none none rfl) (by exact ⟨rfl, rfl, rfl⟩)
      (takes_other rfl) (by exact trivial)⟩
  | ask q => exact ⟨_, does (fun _ => .ask q) (by exact rfl)
      (takes_other rfl) (by exact trivial)⟩
  | assert r => exact ⟨_, does (fun _ => .assert r) (by exact rfl)
      (takes_other rfl) (by exact trivial)⟩
  | mark p => exact ⟨_, does (fun _ => .mark p) (by exact rfl)
      (takes_other rfl) (by exact trivial)⟩
  | require p => exact ⟨_, does (fun _ => .require p) (by exact rfl)
      (takes_other rfl) (by exact trivial)⟩
  | _ => exact hs.elim

end

variable {decl : Decl} {dom : Ctx → Domain} {g : Ctx → Option (TCtl × Nat)} {k₀ : Nat} {R : Root} {u : CSys} {run : Run}
  {ix : List Nat} {L : List Ev}

/-- Where a run of A stands beside the execution every context starts in the domain of its home. -/
theorem Standing.homes (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ x.size R u run ix L) :
    ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c' := fun s c₁ c' d h =>
  H.neat.homes s c₁ c' d (S.wf.lt h) h

/-- A runs the next instruction of the context. -/
theorem Standing.acts
    (H : Standing code decl hw dom x g k₀ x.size R u run ix L)
    (hc : decl.outside c = false) (hst : u.ref.started c = true) (h0 : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some ins) {st : Step} {l' : Ctl}
    (h3 : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c)
      ins (some st) l') : ∃ u' L' p q, (∀ st ∈ [p, q], st.Paces ∧ st.ctx = c) ∧
        Reached code decl hw dom R u' (run ++ st :: [p, q]) L' ∧
          u'.ref = [p, q].foldl Step.apply (st.apply u.ref) := by
  obtain ⟨u', L', p, q, hp, hq, h4, h5, -, -, h6, -, h7, -, -⟩ := H.reached.act H.root hc hst h0 hi h3
  refine ⟨u', L', p, q, fun st h => ?_, h6, h7⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨hp, h4⟩
  · cases List.mem_singleton.mp h
    exact ⟨hq, h5⟩

/-- A context loads the last write of a word: what A reads safely was settled, and one write is the last. -/
theorem Standing.adds_load (S : Several code decl hw dom x)
    (H : Standing code decl hw dom x g k₀ x.size R u run ix L)
    (hc : decl.outside c = false) (hst : u.ref.started c = true) (h0 : u.ref.ended c = false)
    (C : CtlRel x.log c x.size (u.ctl c) t) (h1 : t.owed = none) {r k off : Reg} {ty : Nat}
    (h2 : code.instr t.pc = some (.load r k off .na ty 1)) :
    ∃ e, x.AddsFor code hw decl.outside u.ref c t e := by
  have hx := S.wf
  have hh := S.handoff
  have hP := S.plain
  have hd := H.homes S
  have hi' : code.instr (u.ctl c).pc = some (.load r k off .na ty 1) := by rw [C.pc]; exact h2
  have C' := C.atJoin code
  obtain ⟨u', L', p, q, hps, hR, href⟩ := H.acts hc hst h0 hi' (.load r k off .na ty 1)
  have hset := H.settled S hps hR href hc rfl rfl rfl
  obtain ⟨⟨-, cell, g1, g2, -⟩, -, cell', g3, g4, g5, -⟩ := (hR.safeAt S H.root H.reached.ref).1
  cases g1.symm.trans g3
  obtain ⟨-, a, c', o, lb, kk, pu, du, ly, shp, g6, -⟩ := H.made _ _ g1 g2
  obtain ⟨v, hv⟩ : ∃ v, x.Last x.size _ v := ⟨_, H.even.words _ hset⟩
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := hv.source hx hP S.dur hset ⟨a, _, 0, g6, ⟨g4, g5⟩, rfl⟩
  have ha : ((u.ctl c).atJoin code).addr k off = (t.atJoin code.joinAt).addr k off := C'.addr k off
  rw [show Event.loc _ = _ from ha] at w3 w4 w5
  have hT : x.Takes (.access ((t.atJoin code.joinAt).cap k) ⟨c, .read, (t.atJoin code.joinAt).addr k off, .na, v,
      some w, 1, ty, 0, {}, none, none⟩ none (x.lasting hw c t (.load r k off .na ty 1))) := by
    rintro h ev a' d' ⟨⟩
    exact ⟨⟨rfl, rfl, rfl⟩, .inr ⟨rfl, w, rfl, w1, w2, w3, w4⟩⟩
  obtain ⟨lb', hlb⟩ := cellLabel_exists x x.size ((t.atJoin code.joinAt).cap k)
  exact ⟨_, adds_does hx hh hP hd h1 h2 (by exact ⟨rfl, rfl⟩) hT trivial fun _ => .load r k off .na ty 1 (some w) v lb'
    ((snoc_below hx hh).updateValue w1 w5) (fun _ h => by cases h; exact w1)
      ((snoc_peers hx hh (by exact ⟨rfl, rfl⟩) hP hT hd).cellLabel_end hlb)⟩

/-- A context frees a cell no outside party holds: A would not be safe otherwise. -/
theorem Standing.adds_free (S : Several code decl hw dom x)
    (H : Standing code decl hw dom x g k₀ x.size R u run ix L)
    (hc : decl.outside c = false) (hst : u.ref.started c = true) (h0 : u.ref.ended c = false)
    (C : CtlRel x.log c x.size (u.ctl c) t) (h1 : t.owed = none) {k : Reg}
    (h2 : code.instr t.pc = some (.free k)) :
    ∃ e, x.AddsFor code hw decl.outside u.ref c t e := by
  have hx := S.wf
  have hh := S.handoff
  have hP := S.plain
  have hd := H.homes S
  have hi' : code.instr (u.ctl c).pc = some (.free k) := by rw [C.pc]; exact h2
  have C' := C.atJoin code
  obtain ⟨u', L', p, q, hps, hR, href⟩ := H.acts hc hst h0 hi' (.free k)
  have hk := H.kept S (fun st h => (hps st h).1) hR href hc H.revoked
  obtain ⟨lb, hlb⟩ := cellLabel_exists x x.size ((t.atJoin code.joinAt).cap k)
  have hT : x.Takes (.free c ((t.atJoin code.joinAt).cap k) (x.lasting hw c t (.free k)) (joinLabel (joinLabel lb
      ((t.atJoin code.joinAt).capLab k)) (t.atJoin code.joinAt).ctlLab)) := takes_other rfl
  refine ⟨_, adds_does hx hh hP hd h1 h2 (by exact rfl) hT (fun c' cap h1 h2 h3 => ?_) fun _ =>
    .free k lb ((snoc_peers hx hh (by exact rfl) hP hT hd).cellLabel_end hlb)⟩
  rw [← C'.cap k] at h3 ⊢
  exact hk c' cap h1 h2 h3

/-- A context of the program that owes nothing runs its next instruction, where A stands beside the execution at its end
    and grants what the instruction waits for. -/
theorem Standing.adds (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ x.size R u run ix L)
    (hc : decl.outside c = false) (hst : u.ref.started c = true) (h0 : u.ref.ended c = false)
    (C : CtlRel x.log c x.size (u.ctl c) t) (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (hj : ∀ r, ins = .join r → u.ref.ended (t.reg r) = true)
    (hl : ∀ l r, ins = .lock l r → u.ref.ticket c l = none ∨
      u.ref.locks l = none ∧ u.ref.ticket c l = some (u.ref.serving l)) :
    ∃ e, x.AddsFor code hw decl.outside u.ref c t e := by
  have hx := S.wf
  have hh := S.handoff
  have hP := S.plain
  have hd := H.homes S
  have hi := S.threaded _ _ h2
  have ticks : ∀ {t' : TCtl}, (∀ d r, Silent (x.snoc c (.tick c d r)) hw.hash c x.size (t.atJoin code.joinAt) ins t') →
      ∃ e, x.AddsFor code hw decl.outside u.ref c t e := fun h3 => adds_ticks hx hh hP hd h1 h2 h3
  have does : ∀ {e : Ev} {t' : TCtl}, ((x.snoc c e).DomainAt c x.size (x.domain0 c) →
        Emits (x.snoc c e) hw (x.lasting hw c t) c x.size (t.atJoin code.joinAt) ins e t') →
      e.AddsOf c → x.Takes e → e.Granted decl.outside u.ref c →
      x.AddsFor code hw decl.outside u.ref c t e := fun h3 a b g => adds_does hx hh hP hd h1 h2 a b g h3
  cases ins with
  | load r k off o ty w =>
    obtain ⟨rfl, rfl⟩ := hi
    exact H.adds_load S hc hst h0 C h1 h2
  | store k off v o ty w au =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    refine ⟨_, does (fun _ => .store k off v .na ty 1 none none none 0 rfl
      ((if_pos (rfl : (1 : Width).bytes (t.atJoin code.joinAt).reg = {})).mpr rfl)) ?_ ?_ ?_⟩
    · exact ⟨rfl, rfl⟩
    · exact fun _ _ _ _ h => by cases h; exact ⟨⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · trivial
  | free k => exact H.adds_free S hc hst h0 C h1 h2
  | join r => exact ⟨_, does (fun _ => .join r) rfl (takes_other rfl) (hj r rfl)⟩
  | lock l r =>
    rcases hl l r rfl with h | h
    · exact ⟨_, does (fun _ => .lockWait l r) rfl (takes_other rfl) h⟩
    · exact ⟨_, does (fun _ => .lock l r) rfl (takes_other rfl) h⟩
  | grant k q au =>
    cases hi
    exact adds_gives hx hh hP hd h1 h2 (.inl rfl)
  | share k q => exact adds_gives hx hh hP hd h1 h2 (.inr rfl)
  | spawn | unlock | send | ask | assert | mark | require =>
    exact adds_says hx hh hP hd h1 h2 hi trivial
  | alloc => exact adds_alloc hx hh hP hd h1 h2 S.pool (.inl ⟨_, _, _, _, _, _, _, rfl⟩)
  | allocS => exact adds_alloc hx hh hP hd h1 h2 S.pool (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))
  | allocP => exact adds_alloc hx hh hP hd h1 h2 S.pool (.inr (.inr ⟨_, _, _, _, _, rfl⟩))
  | stop => exact adds_halts hx hh hP hd h1 h2
  | const r v => exact ticks fun _ _ => .const r v
  | arith o r a b => exact ticks fun _ _ => .arith o r a b
  | jump k => exact ticks fun _ _ => .jump k
  | branch r k =>
    by_cases hr : t.reg r = 0
    · exact ticks fun _ _ => .branchNext r k hr
    · exact ticks fun _ _ => .branchTaken r k hr
  | hash r a b => exact ticks fun _ _ => .hash r a b
  | pick k i =>
    refine ticks (t' := { t.atJoin code.joinAt with
      cap := fun r => if r = k then ((x.heldList c x.size)[(t.atJoin code.joinAt).reg i]?).getD noHandle
        else (t.atJoin code.joinAt).cap r
      capLab := fun r => if r = k then joinLabel (joinLabel ((t.atJoin code.joinAt).lab i)
        (t.atJoin code.joinAt).ctlLab) (x.shapeAt x.size) else (t.atJoin code.joinAt).capLab r
      pc := (t.atJoin code.joinAt).pc + 1 }) fun d r => ?_
    · have B := snoc_below (c := c) (e := .tick c d r) hx hh
      have := Silent.pick (x := x.snoc c (.tick c d r)) (hashf := hw.hash) (c := c) (n := x.size)
        (t := t.atJoin code.joinAt) k i fun m h => by rw [snoc_last] at h; cases h
      rw [B.heldList c (Nat.le_refl _), B.shapeAt (Nat.le_refl _)] at this
      exact this
  | take m q =>
    obtain ⟨t', h4⟩ := takes_newest hx hh hP hd (c := c) hw.hash m q (t.atJoin code.joinAt)
    exact ticks h4
  | msgPresent r m => exact ticks fun _ _ => .msgPresent r m
  | msgPayload r m => exact ticks fun _ _ => .msgPayload r m
  | _ => exact hi.elim

end Gabbro.Core.Axiomatic
