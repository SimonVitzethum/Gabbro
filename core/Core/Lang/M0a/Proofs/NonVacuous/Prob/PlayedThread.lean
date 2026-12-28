module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Played
public import Core.Lang.M0a.Proofs.Refuted.Solo

/-
  Context 0 follows its code in a sequence of plain events: one lemma for an instruction without an event with its tick
  and its touch, one for the events that come while the context does nothing, and one for the last instruction.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.Lang.M0a

variable {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {ev : Nat → Ev} {n : Nat} {code : Code} {hw : Hw}

/-- The events from number `k` on. -/
def onward (ev : Nat → Ev) (k n : Nat) : List (Nat × Ev) := (List.range' k (n - k)).map fun i => (i, ev i)

theorem onward_all : onward ev 0 n = (List.range n).map fun i => (i, ev i) := by
  rw [onward, Nat.sub_zero, List.range_eq_range']

theorem onward_cons {k : Nat} (h : k < n) : onward ev k n = (k, ev k) :: onward ev (k + 1) n := by
  rw [onward, onward, show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ, List.map_cons]

/-- It is enough to follow the code while there is a next event. -/
theorem follow_from {k : Nat} {t : TCtl}
    (h : k < n → Thread (played dom dur ev n) code hw 0 t ((k, ev k) :: onward ev (k + 1) n)) :
    Thread (played dom dur ev n) code hw 0 t (onward ev k n) := by
  rcases Nat.lt_or_ge k n with hk | hk
  · rw [onward_cons hk]
    exact h hk
  · rw [onward, Nat.sub_eq_zero_of_le hk]
    exact .done t

/-- Answers may arrive at any time. -/
theorem follow_answer {k : Nat} {t : TCtl} {m : Message} (h : ev k = .recv 0 m)
    (hr : Thread (played dom dur ev n) code hw 0 t (onward ev (k + 1) n)) :
    Thread (played dom dur ev n) code hw 0 t (onward ev k n) :=
  follow_from fun _ => by rw [h]; exact .answer hr

/-- Where nothing but answers comes, the context need not go on. -/
theorem follow_answers {k : Nat} (h : ∀ i, k ≤ i → ∃ m, ev i = .recv 0 m) {t : TCtl} :
    Thread (played dom dur ev n) code hw 0 t (onward ev k n) := by
  generalize hl : n - k = l
  induction l generalizing k with
  | zero => rw [onward, hl]; exact .done t
  | succ l ih =>
      obtain ⟨m, hm⟩ := h k (Nat.le_refl k)
      exact follow_answer hm (ih (fun i hi => h i (Nat.le_of_succ_le hi)) (by omega))

section
variable (hp : ∀ i, (ev i).plain = true) (hh : PlainHw hw) (hd : dom 0 = 0)
include hp hd

theorem played_domain (i : Nat) : (played dom dur ev n).DomainAt 0 i 0 :=
  .inr ⟨fun _ _ _ _ h => played_no hp h rfl, .inr ⟨fun _ _ _ h => played_no hp h rfl, hd⟩⟩

include hh

/-- An instruction without an event, its tick and its touch. -/
theorem follow_quiet {k : Nat} {t t' : TCtl} {ins : Instr} (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (h3 : k < n → Silent (played dom dur ev n) hw.hash 0 k (t.atJoin code.joinAt) ins t')
    (e1 : ev k = .tick 0 1 ins.readsArrival) (e2 : ev (k + 1) = .touch 0 0 0)
    (hr : Thread (played dom dur ev n) code hw 0 { t' with owed := none } (onward ev (k + 2) n)) :
    Thread (played dom dur ev n) code hw 0 t (onward ev k n) := by
  have hl : (played dom dur ev n).LateAt ((k, ev k) :: onward ev (k + 1) n) := by
    intro as j c d rd rest f h4 h5 h6
    have h7 : f = prompt := by
      have h6 : (if j < n then some prompt else none) = some f := h6
      split at h6
      · exact (Option.some.inj h6).symm
      · cases h6
    cases as with
    | nil => rw [h7]; rfl
    | cons a as =>
        obtain ⟨c', m, h8⟩ := h5 a List.mem_cons_self
        rw [← (List.cons.inj h4).1, e1] at h8
        cases h8
  refine follow_from fun hk => .silent (x := played dom dur ev n) 0 _ h1 h2 (h3 hk) (played_domain hp hd k) rfl hl ?_
  have h4 := @Thread.tick (played dom dur ev n) code hw 0
  rw [hh.dur] at h4
  rw [e1]
  refine @h4 _ ⟨ins, _, _, hw.timingCell 0, _, false⟩ k _ rfl rfl (follow_from fun _ => ?_)
  have h5 := @Thread.touch (played dom dur ev n) code hw 0
  rw [hh.touch] at h5
  rw [show ev (k + 1) = .touch 0 (hw.timingCell 0) 0 by rw [hh.cell]; exact e2]
  refine @h5 _ ⟨ins, _, _, hw.timingCell 0, _, true⟩ (k + 1) _ rfl rfl ?_
  exact hr

/-- The last instruction of the context, and after its event nothing but answers. -/
theorem follow_last {k : Nat} {t t' : TCtl} {ins : Instr} (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (h3 : ∀ dur', Emits (played dom dur ev n) hw dur' 0 k (t.atJoin code.joinAt) ins (ev k) t')
    (hr : ∀ i, k < i → ∃ m, ev i = .recv 0 m) :
    Thread (played dom dur ev n) code hw 0 t (onward ev k n) :=
  follow_from fun _ => .emit 0 _ h1 h2 (h3 _) (played_domain hp hd k) rfl (follow_answers hr)

end

/-- A `take` of the answer the sequence begins with, before anything is asked and before another answer comes. -/
theorem take_opening {hashf : Nat → Nat → Nat} (hp : ∀ i, (ev i).plain = true) {k : Nat} {t : TCtl} {msg : Message}
    (m q : Reg) (h0 : ev 0 = .recv 0 msg) (hq : msg.qid = t.reg q) (hk : 0 < k) (hn : k < n)
    (ht : ∀ i, 0 < i → i ≤ k → (∀ c m, ev i ≠ .recv c m) ∧ ∀ c q, ev i ≠ .ask c q) :
    Silent (played dom dur ev n) hashf 0 k t (.take m q) { t with
      msg := fun r => if r = m then some (0, msg) else t.msg r
      msgLab := fun r => if r = m then joinLabel (t.lab q) t.ctlLab else t.msgLab r
      pc := t.pc + 1 } := by
  refine .take m q 0 msg ((played_event (Nat.lt_trans hk hn)).trans (congrArg some h0)) hq (.po ⟨hk, hn⟩)
    (played_uncut hp) (fun j msg' h1 _ h2 _ => .inl ?_) (fun h => ?_) fun m' h => ?_
  · rcases Nat.eq_zero_or_pos j with h3 | h3
    · exact h3
    · exact absurd (played_some h1).2 ((ht j h3 (Nat.le_of_lt (played_forward h2))).1 _ _)
  · refine absurd h (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)))
    refine List.countP_eq_zero.mpr fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [played_event (Nat.lt_trans hi hn)]
    rcases Nat.eq_zero_or_pos i with h3 | h3
    · subst h3
      rw [h0]
      exact Bool.false_ne_true
    · cases h4 : ev i with
      | ask c q' => exact absurd h4 ((ht i h3 (Nat.le_of_lt hi)).2 _ _)
      | _ => exact Bool.false_ne_true
  · exact absurd (played_some h).2 ((ht k hk (Nat.le_refl k)).1 _ _)

end Gabbro.Core.Axiomatic
