module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34B2

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread of context `0` for the shared privacy/guessing body over B
  (NV:290/292 kinds `3` and `4`): the ask, the answer, the take and the payload
  read, then sends of the payload separated by jumps, each instruction with
  its tick and touch under hardware with duration `1`, touch `0` and timing
  cell `0`. The send/jump cycle is proved by induction with the register and
  label invariant of the sending state.
-/

/-- The fold of labels over a filtered control list is zero when the unfiltered
    fold is. -/
theorem foldl_or_filter_zero (l : List (Nat × Nat)) (p : Nat × Nat → Bool) :
    (l.foldl (fun a e => a ||| e.1) 0) = 0 →
    ((l.filter p).foldl (fun a e => a ||| e.1) 0) = 0 := by
  have key : ∀ (l : List (Nat × Nat)) (acc : Nat),
      l.foldl (fun a e => a ||| e.1) acc = acc ||| (l.foldl (fun a e => a ||| e.1) 0) := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp only [List.foldl_nil, Nat.or_zero]
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (acc ||| a.1), ih (0 ||| a.1)]
      simp only [Nat.zero_or, Nat.or_assoc]
  intro h
  have hall : ∀ e ∈ l, e.1 = 0 := by
    induction l with
    | nil =>
      intro e he
      cases he
    | cons a l ih =>
      intro e he
      have h2 : List.foldl (fun a e => a ||| e.1) (0 ||| a.1) l = 0 := by
        have h3 : List.foldl (fun a e => a ||| e.1) 0 (a :: l) = 0 := h
        simpa only [List.foldl_cons] using h3
      rw [key] at h2
      simp only [Nat.zero_or, Nat.or_eq_zero_iff] at h2
      rcases List.mem_cons.mp he with rfl | he
      · exact h2.1
      · exact ih h2.2 e he
  have key2 : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, e.1 = 0) →
      ((l.filter p).foldl (fun a e => a ||| e.1) 0) = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hall
      simp only [List.filter_cons]
      split
      · simp only [List.foldl_cons]
        rw [key, hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem a he))]
        simp only [Nat.zero_or]
      · exact ih (fun e he => hall e (List.mem_cons_of_mem a he))
  exact key2 l hall

/-- The control label of a joined control is zero when the control's is. -/
theorem ctlLab_atJoin_zero {t : TCtl} (h : t.ctlLab = 0) (j : Nat → Option Nat) :
    (t.atJoin j).ctlLab = 0 := by
  simp only [TCtl.atJoin, TCtl.ctlLab] at *
  exact foldl_or_filter_zero t.ctl _ h

/-- The event at an index at least `8` depends only on the remainder. -/
theorem ev34val_ge8 {v s : Nat} (hs : 8 ≤ s) :
    ev34val v s = (match (s - 8) % 5 with
      | 0 => sendEv34 v
      | 1 => tickEv34
      | 2 => touchEv34
      | 3 => tickEv34
      | _ => touchEv34) := by
  unfold ev34val
  rw [if_neg (show ¬ s = 0 by omega), if_neg (show ¬ s = 1 by omega),
    if_neg (show ¬ s = 2 by omega), if_neg (show ¬ s = 3 by omega),
    if_neg (show ¬ s = 4 by omega), if_neg (show ¬ s = 5 by omega),
    if_neg (show ¬ s = 6 by omega), if_neg (show ¬ s = 7 by omega)]
  rfl

theorem ev34val_send {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v s = sendEv34 v := by
  simp only [ev34val_ge8 hs, hm]

theorem ev34val_tick1 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 1) = tickEv34 := by
  have h1 : ((s + 1) - 8) % 5 = 1 := by omega
  simp only [ev34val_ge8 (show 8 ≤ s + 1 by omega), h1]

theorem ev34val_touch2 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 2) = touchEv34 := by
  have h1 : ((s + 2) - 8) % 5 = 2 := by omega
  simp only [ev34val_ge8 (show 8 ≤ s + 2 by omega), h1]

theorem ev34val_tick3 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 3) = tickEv34 := by
  have h1 : ((s + 3) - 8) % 5 = 3 := by omega
  simp only [ev34val_ge8 (show 8 ≤ s + 3 by omega), h1]

theorem ev34val_touch4 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 4) = touchEv34 := by
  have h1 : ((s + 4) - 8) % 5 = 4 := by omega
  simp only [ev34val_ge8 (show 8 ≤ s + 4 by omega), h1]

/-- The only receive of a prefix execution is the answer at index `3`. -/
theorem recv34_cases {v n j : Nat} {m : Message}
    (hj : (x34 v n).event j = some (.recv 0 m)) :
    j = 3 ∧ m = ⟨0, 1, v⟩ := by
  obtain ⟨hj3, he⟩ := x34_event_cases hj
  have h3 : ev34val v j = recvEv34 v := by
    rw [← he]
    simp only [recvEv34]
  unfold ev34val at h3
  split at h3
  · simp only [askEv34, recvEv34, reduceCtorEq] at h3
  · split at h3
    · simp only [tickEv34, recvEv34, reduceCtorEq] at h3
    · split at h3
      · simp only [touchEv34, recvEv34, reduceCtorEq] at h3
      · split at h3
        · rename_i hj3'
          subst hj3'
          refine ⟨rfl, ?_⟩
          have h4 : Ev.recv 0 m = Ev.recv 0 ⟨0, 1, v⟩ := he
          simp only [Ev.recv.injEq, Prod.mk.injEq] at h4
          exact h4.2.symm
        · split at h3
          · simp only [tickTEv34, recvEv34, reduceCtorEq] at h3
          · split at h3
            · simp only [touchEv34, recvEv34, reduceCtorEq] at h3
            · split at h3
              · simp only [tickEv34, recvEv34, reduceCtorEq] at h3
              · split at h3
                · simp only [touchEv34, recvEv34, reduceCtorEq] at h3
                · split at h3
                  · simp only [sendEv34, recvEv34, reduceCtorEq] at h3
                  · split at h3
                    · simp only [tickEv34, recvEv34, reduceCtorEq] at h3
                    · split at h3
                      · simp only [touchEv34, recvEv34, reduceCtorEq] at h3
                      · split at h3
                        · simp only [tickEv34, recvEv34, reduceCtorEq] at h3
                        · simp only [touchEv34, recvEv34, reduceCtorEq] at h3

/-- The event pairs of a suffix of a prefix execution. -/
def suffix34 (v s m : Nat) : List (Nat × Ev) :=
  (List.range' s m).map (fun i => (i, ev34val v i))

/-- Prefix pairs are the suffix from `0`. -/
theorem pairs34_eq_suffix (v n : Nat) : pairs34 v n = suffix34 v 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs34, suffix34] at ih
    simp only [pairs34, suffix34, List.range_succ, List.range'_succ, List.map_append,
      List.map_singleton, Nat.zero_add]
    rw [ih]

/-- A suffix splits at an offset. -/
theorem suffix34_append (v s m k : Nat) :
    suffix34 v s (m + k) = suffix34 v s m ++ suffix34 v (s + m) k := by
  simp only [suffix34, List.range'_append, List.map_append]

/-- Five events of a send/jump cycle, then the rest. -/
theorem suffix34_five (v s k : Nat) :
    suffix34 v s (5 * k + 5) =
      (s, ev34val v s) :: (s + 1, ev34val v (s + 1)) :: (s + 2, ev34val v (s + 2)) ::
        (s + 3, ev34val v (s + 3)) :: (s + 4, ev34val v (s + 4)) ::
        suffix34 v (s + 5) (5 * k) := rfl

end Gabbro.Core.Goal.M1.RefNamed
