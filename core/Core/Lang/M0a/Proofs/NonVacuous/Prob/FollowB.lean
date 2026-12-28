module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.PlayedThread
public import Core.Trusted.Axiomatic.ProbB
import Mathlib.Data.List.TakeWhile

/-
  An adversary of B that plays one sequence of plain events, whatever happened (`playing`): it is a valid one where
  every beginning of the sequence is an execution (`playing_valid`), it decides from its view (`playing_blind`), and an
  event of the histories has probability one or zero (`playing_true`, `playing_false`). A random answer of the sequence
  is one whose distribution leaves no choice.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The adversary that plays `ev`. -/
def playing (dom : Ctx → Nat) (dur : Option (Nat × Nat)) (ev : Nat → Ev) : AdversaryB :=
  fun h => played dom dur ev (h.length + 1)

/-- Its history after `k` steps. -/
def history (dom : Ctx → Nat) (dur : Option (Nat × Nat)) (ev : Nat → Ev) (k : Nat) : List Execution :=
  (List.range k).map fun i => played dom dur ev (i + 1)

/-- No answer of the sequence is left to chance: the hardware draws none, or the question is not random, or its
distribution has one answer and the sequence has that one. -/
def Fated (fresh : Bool) (decl : Decl) (ev : Nat → Ev) : Prop :=
  ∀ k c m, ev k = .recv c m → fresh = false ∨ decl.random m.qid = [] ∨ decl.random m.qid = [1] ∧ m.payload = 0

variable {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {ev ev' : Nat → Ev} {fresh : Bool} {decl : Decl}

theorem history_length (k : Nat) : (history dom dur ev k).length = k := by
  rw [history, List.length_map, List.length_range]

theorem history_succ (k : Nat) :
    history dom dur ev (k + 1) = history dom dur ev k ++ [playing dom dur ev (history dom dur ev k)] := by
  rw [playing, history_length]
  show (List.range (k + 1)).map _ = _
  rw [List.range_succ, List.map_append]
  rfl

theorem history_last {k : Nat} (hk : 0 < k) : lastExec dom (history dom dur ev k) = played dom dur ev k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [history_succ, lastExec, List.getLast?_concat, playing, history_length]
  rfl

theorem history_size (k : Nat) : (lastExec dom (history dom dur ev k)).size = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · rw [history_last hk]
    rfl

theorem history_new (k : Nat) :
    newEvent dom (history dom dur ev k) (playing dom dur ev (history dom dur ev k)) = some (ev k) := by
  rw [newEvent, history_size, playing, history_length]
  exact (if_pos (Nat.lt_succ_self k)).trans (played_event (Nat.lt_succ_self k))

/-- What the hardware draws after `k` steps, and that it changes nothing. -/
theorem history_draw (hs : Fated fresh decl ev) (k : Nat) :
    rndBF fresh decl dom (history dom dur ev k) (playing dom dur ev (history dom dur ev k)) = none ∨
      rndBF fresh decl dom (history dom dur ev k) (playing dom dur ev (history dom dur ev k)) = some [1] ∧
        fillBF fresh dom (history dom dur ev k) (playing dom dur ev (history dom dur ev k)) 0 =
          playing dom dur ev (history dom dur ev k) := by
  cases fresh with
  | false => exact .inl rfl
  | true =>
      show rndB decl dom _ _ = none ∨ rndB decl dom _ _ = some [1] ∧ fillB dom _ _ 0 = _
      unfold rndB fillB
      rw [history_new]
      cases he : ev k with
      | recv c m =>
          rcases hs k c m he with h | h | ⟨h1, h2⟩
          · cases h
          · exact .inl (if_pos h)
          · refine .inr ⟨?_, ?_⟩
            · dsimp only
              rw [h1]
              rfl
            · dsimp only
              rw [show ({ m with payload := 0 } : Message) = m by rw [← h2]]
              have h3 : (fun i => if i = (playing dom dur ev (history dom dur ev k)).size - 1 then some (Ev.recv c m)
                  else (playing dom dur ev (history dom dur ev k)).event i) =
                    (playing dom dur ev (history dom dur ev k)).event := by
                funext i
                split
                · next h =>
                    rw [h, ← he]
                    show some (ev k) = (played dom dur ev _).event ((history dom dur ev k).length + 1 - 1)
                    rw [history_length]
                    exact (played_event (Nat.lt_succ_self k)).symm
                · rfl
              rw [h3]
      | _ => exact .inl rfl

theorem playing_reached (hs : Fated fresh decl ev) {h : List Execution}
    (hr : ReachedBF fresh decl dom (playing dom dur ev) h) : h = history dom dur ev h.length := by
  induction hr with
  | nil => rfl
  | @step h d hd _ ih =>
      rw [List.length_append, List.length_singleton, history_succ, ← ih]
      congr 2
      have h1 := history_draw (dom := dom) (dur := dur) hs h.length
      rw [← ih] at h1
      rcases h1 with h1 | ⟨h1, h2⟩
      · rw [h1]
      · have h3 := (hd _ h1).1
        rw [h1]
        rw [show d = 0 from Nat.lt_one_iff.mp h3]
        exact h2

/-- **The adversary is a valid one** where every beginning of the sequence is an execution. -/
theorem playing_valid (hp : ∀ i, (ev i).plain = true) (hs : Fated fresh decl ev) {E : Execution → Prop} (hE : ∀ n, E
    (played dom dur ev n)) :
    (playing dom dur ev).ValidF fresh E decl dom := by
  intro h d hr hd
  have h1 := playing_reached hs hr
  generalize h.length = k at h1
  subst h1
  have h2 : pickBF fresh decl dom (playing dom dur ev) (history dom dur ev k) d =
      playing dom dur ev (history dom dur ev k) := by
    unfold pickBF
    rcases history_draw (dom := dom) (dur := dur) hs k with h1 | ⟨h1, h2⟩
    · rw [h1]
    · have h3 := (hd _ h1).1
      rw [h1, show d = 0 from Nat.lt_one_iff.mp h3]
      exact h2
  dsimp only
  rw [h2, history_size, playing, history_length]
  have ev_ : ∀ i, i < k → (played dom dur ev (k + 1)).event i = (lastExec dom (history dom dur ev k)).event i ∧
      (played dom dur ev (k + 1)).free i = (lastExec dom (history dom dur ev k)).free i := by
    intro i hi
    rw [history_last (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)]
    exact ⟨(played_event (Nat.lt_succ_of_lt hi)).trans (played_event hi).symm,
      (if_pos (Nat.lt_succ_of_lt hi)).trans (if_pos hi).symm⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, hE _, ?_, fun i hi => (ev_ i hi).2, fun i hi => if_neg (Nat.not_lt.mpr hi)⟩
  · rw [history_size]; exact Nat.le_succ k
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [history_last hk]; rfl
  · intro i hi
    rw [history_size] at hi
    exact (ev_ i hi).1
  · intro i j hi hj
    rw [history_size] at hi hj
    rw [history_last (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)]
    refine ⟨⟨fun h => ⟨h.1, hj⟩, fun h => ⟨h.1, Nat.lt_succ_of_lt hj⟩⟩, ?_⟩
    rw [played_handoff hp, played_handoff hp]
    exact ⟨fun h => ⟨h.1, hj, h.2.2⟩, fun h => ⟨h.1, Nat.lt_succ_of_lt hj, h.2.2⟩⟩
  · show (if k + 1 - 1 < k + 1 then some prompt else none).isSome = true
    rw [Nat.add_sub_cancel, if_pos (Nat.lt_succ_self k)]
    rfl

/-- What is expected of a function of its history is its value. -/
theorem playing_exp (hs : Fated fresh decl ev) (f : List Execution → ℚ) (n : Nat) :
    expBF fresh decl dom (playing dom dur ev) f n = f (history dom dur ev n) := by
  have key : ∀ n k, expOfG (rndBF fresh decl dom) (fillBF fresh dom) (playing dom dur ev) f n
      (history dom dur ev k) = f (history dom dur ev (k + n)) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
        intro k
        unfold expOfG
        rcases history_draw (dom := dom) (dur := dur) hs k with h1 | ⟨h1, h2⟩
        · rw [h1]
          dsimp only
          rw [← history_succ, ih, Nat.add_right_comm]
          rfl
        · rw [h1]
          show ((List.range 1).map fun d => _).sum = _
          rw [List.range_one, List.map_singleton, List.sum_singleton, h2, ← history_succ, ih, Nat.add_right_comm]
          show ((1 : Nat) : ℚ) / ((1 : Nat) : ℚ) * _ = _
          rw [Nat.cast_one, div_one, one_mul]
          rfl
  refine (key n 0).trans ?_
  rw [Nat.zero_add]

/-- **What holds of its history has probability one.** -/
theorem playing_true (hs : Fated fresh decl ev) {P : List Execution → Prop} {n : Nat} (h : P (history dom dur ev n)) :
    probBF fresh decl dom (playing dom dur ev) P n = 1 := by
  unfold probBF
  rw [playing_exp hs]
  exact if_pos h

/-- **What does not hold of its history has probability zero.** -/
theorem playing_false (hs : Fated fresh decl ev) {P : List Execution → Prop} {n : Nat}
    (h : ¬ P (history dom dur ev n)) : probBF fresh decl dom (playing dom dur ev) P n = 0 := by
  unfold probBF
  rw [playing_exp hs]
  exact if_neg h

/-- The hardware does nothing in it. -/
theorem playing_before (hp : ∀ i, (ev i).plain = true) (n : Nat) :
    beforeHwB (history dom dur ev n) = history dom dur ev n := by
  refine List.takeWhile_eq_self_iff.mpr fun x hx => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  refine @decide_eq_true _ (Classical.propDecidable _) fun i => ⟨fun h => played_no hp h rfl, fun h => played_no hp h
      rfl,
    fun _ _ h => played_no hp h rfl⟩

/-- No random question is answered more often than it was asked where none is answered at all. -/
theorem playing_once (hs : ∀ k c m, ev k = .recv c m → decl.random m.qid = []) :
    (playing dom dur ev).OncePerAskF fresh decl dom := by
  intro h c m hr h1 h2
  have h3 := playing_reached (fun k c m hk => .inr (.inl (hs k c m hk))) hr
  generalize h.length = k at h3
  subst h3
  rw [history_new] at h1
  exact absurd (hs k c m (Option.some.inj h1)) h2

end Gabbro.Core.Axiomatic
