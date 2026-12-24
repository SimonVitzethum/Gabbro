module
public import Core.Trusted.Proofs.Solo.Next.Goes
public import Core.Trusted.Proofs.Solo.Reads
public import Core.Trusted.Proofs.Solo.Change
public import Core.Trusted.Axiomatic.Liveness

/-
  What the program context of a solo execution can do next from a control: pay the tick or the touch it owes, run an
  instruction without an event up to its tick, load the last value of a cell of its own.
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- The program context can follow the code from the control `t` at the end of `x` with the event `e`. -/
structure Execution.Adds (x : Execution) (code : Code) (hw : Hw) (t : TCtl) (e : Ev) : Prop where
  adds : e.Adds
  takes : x.Takes e
  frees : ∀ hd d s, e = .free 0 hd d s → ∃ a n, x.Mine a hd.base n hd.gen
  runs : Thread (x.snoc 0 e) code hw 0 t [(x.size, e)]

variable {x : Execution} {hw : Hw} {code : Code} {t t' : TCtl} {ins : Instr}

section
variable (S : Solo x hw) (hh : x.handoff = canonicalHandoff x.event)
include S hh

/-- The context pays its tick, or its touch. -/
theorem Solo.owes {p : Pending} (h : t.owed = some p) : ∃ e, x.Adds code hw t e := by
  cases ht : p.ticked with
  | false =>
    exact ⟨.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival, rfl, nofun, nofun, .tick h ht (.done _)⟩
  | true =>
    refine ⟨.touch 0 p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch), rfl, nofun, nofun, ?_⟩
    have B := snoc_below (c := 0) (e := .touch 0 p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch)) S.wf hh
    have := Thread.touch (x := x.snoc 0 (.touch 0 p.cell (hw.touch (x.uarchAt x.size p.cell) p.ins p.touch)))
      (code := code) (hw := hw) (c := 0) (i := x.size) h ht (.done _)
    rwa [B.uarchAt (Nat.le_refl _)] at this

/-- The context runs an instruction without an event up to its tick. -/
theorem Solo.ticks (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (h3 : ∀ d r, Silent (x.snoc 0 (.tick 0 d r)) hw.hash 0 x.size (t.atJoin code.joinAt) ins t') :
    ∃ e, x.Adds code hw t e := by
  let w := x.uarchAt x.size (hw.timingCell (x.domain0 0))
  refine ⟨.tick 0 (hw.dur ins w (t.view x x.size ins)) ins.readsArrival, rfl, nofun, nofun, ?_⟩
  have h4 := h3 (hw.dur ins w (t.view x x.size ins)) ins.readsArrival
  have T := S.twin (e := .tick 0 (hw.dur ins w (t.view x x.size ins)) ins.readsArrival) hh rfl
  have hv := T.view t (Nat.le_refl _) ins
  have hu : _ = w := T.uarchAt (Nat.le_refl _) (hw.timingCell (x.domain0 0))
  revert T hv hu h4
  generalize hz : x.snoc 0 (.tick 0 (hw.dur ins w (t.view x x.size ins)) ins.readsArrival) = z
  intro h4 T hv hu
  refine .silent (x.domain0 0) w h1 h2 h4 ((domain_plain T.py).mpr (by rw [T.domain0])) hu
    (fun _ j _ _ _ _ _ _ _ h => by rw [← hz] at h; cases h) ?_
  rw [← hv]
  exact .tick (p := ⟨ins, t.view z x.size ins, _, _, w, false⟩) rfl rfl (.done _)

/-- How long an instruction takes at the end of the execution. -/
def _root_.Gabbro.Core.Axiomatic.Execution.lasts (x : Execution) (hw : Hw) (t : TCtl) (ins : Instr) : Nat :=
  hw.dur ins (x.uarchAt x.size (hw.timingCell (x.domain0 0))) (t.view x x.size ins)

/-- The context runs an instruction with its event. -/
theorem Solo.does {e : Ev} (h1 : t.owed = none) (h2 : code.instr t.pc = some ins) (ha : e.Adds) (ht : x.Takes e)
    (hf : ∀ hd d s, e = .free 0 hd d s → ∃ a n, x.Mine a hd.base n hd.gen)
    (h3 : Emits (x.snoc 0 e) hw (x.lasts hw t) 0 x.size (t.atJoin code.joinAt) ins e t') : x.Adds code hw t e := by
  have T := S.twin hh ha
  refine ⟨ha, ht, hf, .emit (t' := t') (x.domain0 0) (x.uarchAt x.size (hw.timingCell (x.domain0 0))) h1 h2 ?_
    ((domain_plain T.py).mpr rfl) (T.uarchAt (Nat.le_refl _) _) (.done _)⟩
  rw [show (fun ins' => hw.dur ins' (x.uarchAt x.size (hw.timingCell (x.domain0 0)))
    (t.view (x.snoc 0 e) x.size ins')) = x.lasts hw t from
    funext fun ins' => by rw [T.view t (Nat.le_refl _) ins']; rfl]
  exact h3

/-- The context stops. -/
theorem Solo.halts (h1 : t.owed = none) (h2 : code.instr t.pc = some .stop) : ∃ e, x.Adds code hw t e := by
  refine ⟨.endCtx 0 (t.atJoin code.joinAt).ctlLab, rfl, nofun, nofun, ?_⟩
  have T := S.twin (e := .endCtx 0 (t.atJoin code.joinAt).ctlLab) hh rfl
  exact .stop (x.domain0 0) h1 h2 ((domain_plain T.py).mpr rfl)
    ⟨List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩

/-- The label of a cell of the context in use is public. -/
theorem Solo.mark {e : Ev} (ha : e.Adds) {a n : Nat} {h : Handle} (hm : x.Mine a h.base n h.gen)
    (ht : x.Tidy x.size) (hl : x.Alive a h.base h.gen x.size) : (x.snoc 0 e).CellLabel x.size h 0 := by
  have T := S.twin hh ha
  obtain ⟨o, hc⟩ := hm.created S
  refine .inl ⟨a, n, o, .data, 0, .live, hl.lt, T.created hl.lt hc, ?_, fun h => by cases h⟩
  rw [T.cellsAt (Nat.le_refl _)]
  exact S.recorded hm ht hl

omit hh in
/-- A load of the last value the context stored to a word of a cell of its own. -/
theorem Solo.takes {a b n g l w v d : Nat} {h : Handle} (ht : x.Tidy x.size) (hm : x.Mine a b n g)
    (ha : x.Alive a b g x.size) (h1 : b ≤ l) (h2 : l < b + n) (hw' : x.Newest a l x.size w v) :
    x.Takes (.access h ⟨0, .read, l, .na, v, some w, 1, 0, 0, {}, none, none⟩ none d) ∧ w < x.size ∧
      x.UpdateValue w l v := by
  obtain ⟨o, da, sh, hae⟩ := id hm
  have hwj : w < x.size := by rcases hw'.is with ⟨rfl, -, h⟩ | ⟨-, h, -⟩ <;> exact h
  have haw : a ≤ w := by
    rcases hw'.is with ⟨rfl, -, h⟩ | ⟨h, -⟩ <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt h
  refine ⟨?_, hwj, ?_⟩
  · intro h' ev a' d' he
    cases he
    refine ⟨⟨rfl, rfl, rfl⟩, .inr ⟨rfl, w, rfl, hwj, fun k h3 h4 => ha.up k (Nat.lt_of_le_of_lt haw h3) h4,
      fun u hu h3 h4 => ?_, ?_⟩⟩
    · have hwu := S.wf.hbForward _ _ h4
      rcases S.touched ht hm ha hu h1 h2 h3 with h5 | rfl | ⟨-, v', h5⟩
      · exact absurd (S.wf.hbForward _ _ h5) (Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_of_le_of_lt haw hwu)))
      · exact absurd hwu (Nat.not_lt.mpr haw)
      · exact hw'.last u v' hwu hu h5
    · rcases hw'.is with ⟨rfl, rfl, -⟩ | ⟨-, -, _, _, _, h3⟩
      · exact .inr ⟨.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hae, h1, h2, S.no_keep⟩, rfl⟩
      · exact .inl ⟨_, _, _, _, h3, rfl, rfl, rfl⟩
  · rcases hw'.is with ⟨rfl, rfl, -⟩ | ⟨-, -, _, _, _, h3⟩
    · exact .inr (.inl ⟨.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hae⟩, rfl⟩)
    · exact .inl ⟨_, _, _, _, h3, rfl⟩

omit hh in
/-- The newest answer to the question `q` since the last crash, or none: what a take at the end finds. -/
theorem Solo.newestAnswer (q : Nat) : (∃ i m, i < x.size ∧ x.event i = some (.recv 0 m) ∧ m.qid = q ∧
    (∀ k, i < k → k < x.size → ¬ x.Down k) ∧ ∀ i' m', x.event i' = some (.recv 0 m') → m'.qid = q →
      (∀ k, i' < k → k < x.size → ¬ x.Down k) → i' ≤ i) ∨
    ∀ i m, x.event i = some (.recv 0 m) → m.qid = q → ∃ k, i < k ∧ k < x.size ∧ x.Down k := by
  classical
  have main : ∀ n, (∃ i m, i < n ∧ x.event i = some (.recv 0 m) ∧ m.qid = q ∧
      (∀ k, i < k → k < x.size → ¬ x.Down k) ∧ ∀ i' m', i' < n → x.event i' = some (.recv 0 m') → m'.qid = q →
        (∀ k, i' < k → k < x.size → ¬ x.Down k) → i' ≤ i) ∨
      ∀ i m, i < n → x.event i = some (.recv 0 m) → m.qid = q → ¬ ∀ k, i < k → k < x.size → ¬ x.Down k := by
    intro n
    induction n with
    | zero => exact .inr fun i _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      by_cases h : ∃ m, x.event n = some (.recv 0 m) ∧ m.qid = q ∧ ∀ k, n < k → k < x.size → ¬ x.Down k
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
  · exact .inl ⟨i, m, h1, h2, h3, h4, fun i' m' h6 => h5 i' m' (S.wf.lt h6) h6⟩
  · refine .inr fun i m h1 h2 => ?_
    obtain ⟨k, h3⟩ := Classical.not_forall.mp (h i m (S.wf.lt h1) h1 h2)
    obtain ⟨h4, h3⟩ := Classical.not_imp.mp h3
    obtain ⟨h5, h3⟩ := Classical.not_imp.mp h3
    exact ⟨k, h4, h5, Classical.not_not.mp h3⟩

/-- A take at the end of the execution finds the newest answer. -/
theorem Solo.takeAtEnd (hf : Nat → Nat → Nat) (m q : Reg) (t : TCtl) : ∃ t', ∀ d r,
    Silent (x.snoc 0 (.tick 0 d r)) hf 0 x.size t (.take m q) t' := by
  have tick : ∀ {d r}, AtTick (x.snoc 0 (.tick 0 d r)) 0 x.size := fun m h => by
    rw [snoc_last] at h; cases h
  have between : ∀ {d r i}, (x.snoc 0 (.tick 0 d r)).CrashBetween i x.size ↔ ∃ k, i < k ∧ k < x.size ∧ x.Down k := by
    intro d r i
    have T := S.twin (e := .tick 0 d r) hh rfl
    rw [T.wy.crash_iff (snoc_last (c := 0) (e := .tick 0 d r))]
    exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, h2, h3, T.symm.crash h3 h1⟩, fun ⟨k, h1, h2, h3⟩ => ⟨k, T.crash h2 h3, h1, h2⟩⟩
  have old : ∀ {d r i m}, (x.snoc 0 (.tick 0 d r)).event i = some (.recv 0 m) → x.event i = some (.recv 0 m) := by
    intro d r i m h
    rcases snoc_cases S.wf h with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · cases h
  have opens : ∀ {d r}, (x.snoc 0 (.tick 0 d r)).OpenAsk x.size 0 (t.reg q) ↔ x.OpenAsk x.size 0 (t.reg q) :=
    fun {d r} => (S.twin (e := .tick 0 d r) hh rfl).openAsk (Nat.le_refl _)
  by_cases hq : x.OpenAsk x.size 0 (t.reg q)
  · exact ⟨_, fun d r => .takeNone m q (.inl (opens.mpr hq)) tick⟩
  rcases S.newestAnswer (t.reg q) with ⟨i, msg, h1, h2, h3, h4, h5⟩ | h
  · refine ⟨{ t with
      msg := fun r => if r = m then some (i, msg) else t.msg r
      msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r
      pc := t.pc + 1 }, fun d r => ?_⟩
    have T := S.twin (e := .tick 0 d r) hh rfl
    refine .take m q i msg (T.old h1 h2) h3 (T.wy.hbSame (T.old h1 h2) (snoc_last (c := 0)) rfl rfl rfl h1)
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
end Gabbro.Core.Axiomatic
