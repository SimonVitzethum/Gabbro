module

public import Core.Trusted.Proofs.Memory.Order.Parts
public import Core.Trusted.Proofs.Memory.Order.Forward
public import Core.Trusted.Goal.Legs2

/-
  Executions of B that consist of the plain events of context 0, one after the other: ticks, touches, questions, answers
  and messages. Such a sequence is an execution as soon as the context follows its code in it (`played_execution`), and
  it may record that no answer came between an instruction and its tick.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event of context 0 that touches no memory and concerns no other context. -/
def Ev.plain : Ev → Bool
  | .tick c _ _ | .touch c _ _ | .ask c _ | .recv c _ | .send c _ _ false none => c == 0
  | _ => false

/-- What such an execution records at an event: nothing stood between an instruction and its tick. -/
def prompt : Free :=
  ⟨fun _ => ⟨0, fun _ => 0, fun _ => noHandle, fun _ => none, fun _ => 0, fun _ => 0, fun _ => 0, [], fun _ => false,
    none⟩, 0⟩

/-- The first `n` events of `ev`, one after the other. -/
def played (dom : Ctx → Nat) (dur : Option (Nat × Nat)) (ev : Nat → Ev) (n : Nat)
    (img : Nat → Nat := fun _ => 0) (ua : Nat → Nat := fun _ => 0) : Execution where
  size := n
  event := fun i => if i < n then some (ev i) else none
  po := fun i j => i < j ∧ j < n
  handoff := canonicalHandoff fun i => if i < n then some (ev i) else none
  domain0 := dom
  durRegion := dur
  img0 := img
  ua0 := ua
  free := fun i => if i < n then some prompt else none

variable {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {ev : Nat → Ev} {n : Nat} {img ua : Nat → Nat}

theorem played_event {i : Nat} (h : i < n) : (played dom dur ev n img ua).event i = some (ev i) := if_pos h

theorem played_some {i : Nat} {e : Ev} (h : (played dom dur ev n img ua).event i = some e) : i < n ∧ ev i = e := by
  have h : (if i < n then some (ev i) else none) = some e := h
  split at h
  · next hi => exact ⟨hi, Option.some.inj h⟩
  · cases h

theorem played_forward {i j : Nat} (h : Hb (played dom dur ev n img ua) i j) : i < j := by
  induction h with
  | po h => exact h.1
  | sw h => exact (h.forth (x := played dom dur ev n img ua) (fun _ _ h => And.left h) rfl).1
  | trans _ _ h1 h2 => exact Nat.lt_trans h1 h2

theorem plain_ctx {e : Ev} (h : e.plain = true) : e.ctx = 0 ∧ e.ofHw = false := by
  unfold Ev.plain at h
  split at h <;> first | exact ⟨beq_iff_eq.mp h, rfl⟩ | cases h

section
variable (hp : ∀ i, (ev i).plain = true)
include hp

theorem played_plain {i : Nat} {e : Ev} (h : (played dom dur ev n img ua).event i = some e) : e.plain = true :=
  (played_some h).2 ▸ hp i

/-- An event that is not plain does not occur. -/
theorem played_no {i : Nat} {e : Ev} (h : (played dom dur ev n img ua).event i = some e) (he : e.plain = false) {P :
    Prop} : P
    :=
  absurd (he.symm.trans (played_plain hp h)) Bool.false_ne_true

theorem played_uncut {i j : Nat} : ¬ (played dom dur ev n img ua).CrashBetween i j :=
  fun ⟨_, h, _⟩ => h.elim (fun h => played_no hp h rfl) fun h => played_no hp h rfl

/-- The one order between events besides that of the program: a question before its answers. -/
theorem played_handoff {i j : Nat} : (played dom dur ev n img ua).handoff i j ↔ i < j ∧ j < n ∧
    ∃ c q m, ev i = .ask c q ∧ ev j = .recv c m ∧ m.qid = q := by
  constructor
  · intro h
    rcases h.2 with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, h | h⟩ | ⟨_, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h | h, _⟩ | ⟨_, _, _, h, _⟩
    all_goals first
      | exact played_no (dom := dom) (dur := dur) (img := img) (ua := ua) (n := n) (i := i) hp h rfl
      | exact played_no (dom := dom) (dur := dur) (img := img) (ua := ua) (n := n) (i := j) hp h rfl
      | skip
    have h2 := played_some (dom := dom) (dur := dur) (img := img) (ua := ua) h2
    exact ⟨h.1, h2.1, c, q, m, (played_some (dom := dom) (dur := dur) (img := img) (ua := ua) h1).2, h2.2, h3⟩
  · rintro ⟨h1, h2, c, q, m, h3, h4, h5⟩
    exact ⟨h1, .inr (.inr (.inr (.inr (.inr (.inl ⟨c, q, m, h3 ▸ played_event (dom := dom) (dur := dur) (img := img)
        (ua := ua)
      (Nat.lt_trans h1 h2), h4 ▸ played_event (dom := dom) (dur := dur) (img := img) (ua := ua) h2, h5⟩)))))⟩

theorem played_wellFormed : (played dom dur ev n img ua).WellFormed where
  domain i := by
    show (if i < n then some (ev i) else none).isSome = true ↔ i < n
    split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h => exact ⟨fun h1 => absurd h1 Bool.false_ne_true, fun h1 => absurd h1 h⟩
  poSameCtx _ _ _ _ _ h1 h2 := (plain_ctx (played_plain hp h1)).1.trans (plain_ctx (played_plain hp h2)).1.symm
  poIrrefl _ h := Nat.lt_irrefl _ h.1
  poTrans _ _ _ h1 h2 := ⟨Nat.lt_trans h1.1 h2.1, h2.2⟩
  poTotal _ _ _ _ hn h1 h2 _ _ _ :=
    (Nat.lt_or_gt_of_ne hn).imp (fun h => ⟨h, (played_some h2).1⟩) fun h => ⟨h, (played_some h1).1⟩
  poProgram _ _ _ _ _ h1 h2 := ⟨(plain_ctx (played_plain hp h1)).2, (plain_ctx (played_plain hp h2)).2⟩
  handoffShape i j h := by
    obtain ⟨h1, h2, c, q, m, h3, h4, h5⟩ := (played_handoff hp).mp h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨c, q, m, h3 ▸ played_event (Nat.lt_trans h1 h2), h4 ▸ played_event h2,
      h5⟩)))))
  crashIn _ _ h := h.elim (fun h => played_no hp h rfl) fun h => played_no hp h rfl
  crashOut _ _ h := h.elim (fun h => played_no hp h rfl) fun h => played_no hp h rfl
  hbForward _ _ h := played_forward h
  poIn _ _ h := ⟨Nat.lt_trans h.1 h.2, h.2⟩

theorem played_uncreated {a b s g o l p : Nat} {k : CellKind} :
    ¬ (played dom dur ev n img ua).Created a b s g o l k p :=
  fun h => h.elim (fun ⟨_, _, _, _, h⟩ => played_no hp h rfl) fun ⟨_, _, _, _, _, h⟩ => played_no hp h rfl

theorem played_runtime : Runtime (played dom dur ev n img ua) where
  disjoint := ⟨fun _ _ _ _ _ _ _ _ h => absurd h (played_uncreated hp),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (played_uncreated hp)⟩
  freshGen := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => played_no hp h rfl
  readsFrom := fun _ _ _ _ _ _ h => played_no hp h rfl
  coherent := fun _ _ _ _ _ _ h => played_no hp h rfl
  lockExclusive := fun _ _ _ _ _ _ _ h => played_no hp h rfl
  fresh := fun _ _ _ _ _ h => played_no hp h rfl
  crashTotal := fun _ _ h => h.elim (fun h => played_no hp h rfl) fun h => played_no hp h rfl
  waitsOrdered := fun _ _ _ _ _ h => played_no hp h rfl
  lockFifo := fun _ _ _ _ _ _ _ h => played_no hp h rfl
  scOrder := ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, fun _ _ _ _ => Nat.lt_or_gt_of_ne,
    fun _ _ _ _ => played_forward, fun _ _ _ _ _ _ _ h => played_no hp h rfl,
    fun _ _ _ _ _ _ h => played_no hp h rfl⟩
  rmwAtomic := fun _ _ _ _ _ _ _ _ _ _ h => played_no hp h rfl
  joinEnded := fun _ _ _ h => played_no hp h rfl
  waitBeforeAcquire := fun _ _ _ _ h => played_no hp h rfl
  waitOnce := fun _ _ _ _ h => played_no hp h rfl
  partsInLine := partsInLine_whole fun _ _ _ _ _ h => played_no hp h rfl
  leavesOne _ h := (h.elim (fun h => played_no hp h rfl) fun h => played_no hp h rfl : False).elim

/-- The events of context 0. -/
theorem played_own : (played dom dur ev n img ua).EventsOf 0 ((List.range n).map fun i => (i, ev i)) := by
  refine ⟨fun i e h _ => List.mem_map.mpr ⟨i, List.mem_range.mpr (played_some h).1, by rw [(played_some h).2]⟩,
    fun p h => ?_, ?_⟩
  · obtain ⟨i, h1, rfl⟩ := List.mem_map.mp h
    exact ⟨played_event (List.mem_range.mp h1), .inl (plain_ctx (hp i))⟩
  · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun _ h h1 => ?_)
    exact .po ⟨h1, List.mem_range.mp h⟩

/-- **A sequence of plain events in which context 0 follows its code is an execution of B.** -/
theorem played_execution {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance : Ctx → Nat}
    {t0 : Ctx → TCtl} (h0 : outside 0 = false)
    (h : Thread (played dom dur ev n img ua) code hw 0 (t0 0) ((List.range n).map fun i => (i, ev i))) :
    ExecutionOfFrom code hw outside device clearance dom t0 img ua (played dom dur ev n img ua) := by
  refine ⟨rfl, rfl, played_wellFormed hp, rfl, played_runtime hp, fun _ _ _ h => played_no hp h rfl,
    fun _ _ _ h => played_no hp h rfl, fun _ _ _ h => played_no hp h rfl, fun _ _ _ _ _ _ _ h => played_no hp h rfl,
    fun _ _ _ _ h => played_no hp h rfl, fun _ _ _ _ h => played_no hp h rfl, fun _ _ _ h => played_no hp h rfl,
    fun _ _ _ h => played_no hp h rfl, fun _ _ _ _ h => played_no hp h rfl, fun _ h => played_no hp h rfl,
    fun _ h => played_no hp h rfl, fun _ _ _ h => played_no hp h rfl, fun _ h => played_no hp h rfl,
    fun _ h => played_no hp h rfl, fun _ => ⟨(· < ·), Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans,
      fun _ _ _ _ => Nat.lt_or_gt_of_ne, fun _ _ _ _ => played_forward, fun _ _ _ _ _ _ _ h => played_no hp h rfl,
      fun _ _ _ _ _ _ h => played_no hp h rfl⟩, fun _ _ _ h => played_no hp h rfl,
    fun _ _ h => played_no hp h rfl, fun _ _ _ h => played_no hp h rfl, fun _ _ h => played_no hp h rfl,
    fun _ _ h => played_no hp h rfl, fun _ _ _ _ h => played_no hp h rfl, fun _ _ _ h => played_no hp h rfl,
    fun c => ?_, rfl⟩
  by_cases hc : c = 0
  · subst hc
    exact ⟨_, played_own hp, fun _ => ⟨h, fun h => absurd rfl h, fun _ _ _ _ h => played_no hp h rfl,
      fun _ _ _ _ h => played_no hp h rfl⟩, fun h1 =>
        absurd (h0.symm.trans h1) Bool.false_ne_true⟩
  · refine ⟨[], ⟨fun i e h1 h2 => ?_, fun _ h => absurd h List.not_mem_nil, .nil⟩,
      fun _ => ⟨.done _, fun _ _ h => absurd h List.not_mem_nil, fun _ _ _ _ _ _ h => absurd h List.not_mem_nil,
        fun _ _ _ _ _ _ h => absurd h List.not_mem_nil⟩, fun _ _ h => absurd h List.not_mem_nil⟩
    rcases h2 with h2 | rfl | rfl
    · exact absurd (h2.1.symm.trans (plain_ctx (played_plain hp h1)).1) hc
    · exact played_no hp h1 rfl
    · exact played_no hp h1 rfl

end

end Gabbro.Core.Axiomatic
