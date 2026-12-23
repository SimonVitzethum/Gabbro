module

public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Solo.Walk
public import Core.Trusted.Proofs.Solo.Cells

/-
  The questions of the program context a state of A has counted are those of an execution of B (`Tallied`), kept event
  by event, so that a question is open in the state exactly when it is open in the execution.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {n : Nat} {s s' : State}

open Classical in
/-- How many events before `n` and after the last crash `P` picks. -/
noncomputable def Execution.tally (x : Execution) (P : Option Ev → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if x.Down n then 0 else x.tally P n + if P (x.event n) = true then 1 else 0

theorem Execution.WellFormed.tally (h : x.WellFormed) {P : Option Ev → Bool}
    (hP : P (some .crash) = false ∧ P (some .crashWarm) = false) : x.picked P n = x.tally P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Execution.tally
    split
    · rename_i hd
      exact picked_crash hP hd fun k hk => h.hbDown hd hk
    · rename_i hd
      rw [picked_succ (fun i hi => h.hbForward _ _ hi) hd, ih]

/-- The state has counted the asks and the answers of the program context before event `n`, since the last crash. -/
structure Tallied (x : Execution) (n : Nat) (s : State) : Prop where
  asks : ∀ q, s.askedBy.count (0, q) = x.tally (evAsks 0 q) n
  heard : ∀ q, s.received.countP (fun p => p.1 == 0 && p.2.qid == q) = x.tally (evAnswers 0 q) n

namespace Tallied

theorem openAsk (T : Tallied x n s) (h : x.WellFormed) (q : Nat) : Ref.openAsk s 0 q ↔ x.OpenAsk n 0 q := by
  rw [Ref.openAsk, Execution.OpenAsk, askCount_eq, recvCount_eq, h.tally ⟨rfl, rfl⟩, h.tally ⟨rfl, rfl⟩, T.asks,
    T.heard]

theorem congr (T : Tallied x n s) (h1 : s'.received = s.received) (h2 : s'.askedBy = s.askedBy) : Tallied x n s' where
  asks := by rw [h2]; exact T.asks
  heard := by rw [h1]; exact T.heard

theorem empty (h1 : s.received = []) (h2 : s.askedBy = []) : Tallied x 0 s where
  asks _ := by rw [h2]; rfl
  heard _ := by rw [h1]; rfl

theorem crash (hd : x.Down n) (h1 : s.received = []) (h2 : s.askedBy = []) : Tallied x (n + 1) s where
  asks _ := by rw [h2, Execution.tally, if_pos hd]; rfl
  heard _ := by rw [h1, Execution.tally, if_pos hd]; rfl

/-- An event that is no ask and no answer of the program context. -/
theorem next (T : Tallied x n s) (hd : ¬ x.Down n) (hr : ∀ m, x.event n ≠ some (.recv 0 m))
    (ha : ∀ q, x.event n ≠ some (.ask 0 q)) (h1 : s'.received = s.received) (h2 : s'.askedBy = s.askedBy) :
    Tallied x (n + 1) s' where
  asks q := by
    rw [h2, Execution.tally, if_neg hd, if_neg fun h => ha q (evAsks_iff.mp h)]
    exact T.asks q
  heard q := by
    rw [h1, Execution.tally, if_neg hd, if_neg fun h => by obtain ⟨m, h, -⟩ := evAnswers_iff.mp h; exact hr m h]
    exact T.heard q

theorem ask (T : Tallied x n s) {q : Nat} (he : x.event n = some (.ask 0 q)) (h1 : s'.received = s.received)
    (h2 : s'.askedBy = s.askedBy ++ [(0, q)]) : Tallied x (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  constructor
  · intro q'
    rw [h2, Execution.tally, if_neg hd, List.count_append, T.asks, List.count_singleton]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rw [he, evAsks_iff, beq_iff_eq]
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  · intro q'
    rw [h1, Execution.tally, if_neg hd, if_neg fun h => by
      obtain ⟨m, h, -⟩ := evAnswers_iff.mp h; cases he.symm.trans h]
    exact T.heard q'

theorem recv (T : Tallied x n s) {m : Message} {a : Msg} (he : x.event n = some (.recv 0 m)) (hm : m.qid = a.qid)
    (h1 : s'.received = s.received ++ [(0, a)]) (h2 : s'.askedBy = s.askedBy) : Tallied x (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  constructor
  · intro q'
    rw [h2, Execution.tally, if_neg hd, if_neg fun h => by cases he.symm.trans (evAsks_iff.mp h)]
    exact T.asks q'
  · intro q'
    rw [h1, Execution.tally, if_neg hd, List.countP_append, T.heard, List.countP_singleton]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rw [he, evAnswers, hm]

end Tallied

end Gabbro.Core.Axiomatic
