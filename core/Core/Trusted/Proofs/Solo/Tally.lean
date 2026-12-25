module

public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Solo.Walk
public import Core.Trusted.Proofs.Solo.Cells
public import Core.Trusted.Reading

/-
  The questions and answers of a context a state of A has counted are those of an execution of B (`Answered`), kept
  event by event: a question is open in the state exactly when it is open in the execution, and a take shows the same
  answer.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {c n : Nat} {s s' : State}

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

/-- The answers to question `q` context `c` received, in their order. -/
def _root_.Gabbro.Core.Ref.State.heardBy (s : State) (c : Ctx) (q : Nat) : List (Ctx × Msg) :=
  s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = q)

theorem newest_heard (s : State) (c : Ctx) (q : Nat) :
    newestReceived s c q = ((s.heardBy c q).getLast?).map Prod.snd := rfl

theorem count_heard (s : State) (c : Ctx) (q : Nat) :
    s.received.countP (fun p => p.1 == c && p.2.qid == q) = (s.heardBy c q).length := by
  rw [List.countP_eq_length_filter]
  refine congrArg List.length (List.filter_congr fun p _ => ?_)
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq]

/-- One answer more is one more to its question in its context. -/
theorem heardBy_recv {a : Msg} (h : s'.received = s.received ++ [(c, a)]) (d : Ctx) (q : Nat) :
    s'.heardBy d q = s.heardBy d q ++ if c = d ∧ a.qid = q then [(c, a)] else [] := by
  unfold State.heardBy
  rw [h, List.filter_append]
  refine congrArg _ ?_
  by_cases h1 : c = d ∧ a.qid = q
  · rw [if_pos h1]
    exact List.filter_cons_of_pos (by exact decide_eq_true h1)
  · rw [if_neg h1]
    exact List.filter_cons_of_neg (p := fun p : Ctx × Msg => decide (p.1 = d ∧ p.2.qid = q)) (by
      rw [decide_eq_true_eq]; exact h1)

/-- The newest answer to question `q` that reached context `c` before event `n`, with no crash since. -/
def Execution.Told (x : Execution) (c n q : Nat) (m : Message) : Prop :=
  m.qid = q ∧ ∃ j, j < n ∧ x.event j = some (.recv c m) ∧ (∀ k, j < k → k < n → ¬ x.Down k) ∧
    ∀ j' m', j < j' → j' < n → x.event j' = some (.recv c m') → m'.qid ≠ q

theorem Execution.Told.next {q : Nat} {m : Message} (h : x.Told c n q m) (hd : ¬ x.Down n)
    (hr : ∀ m', x.event n = some (.recv c m') → m'.qid ≠ q) : x.Told c (n + 1) q m := by
  obtain ⟨h1, j, h2, h3, h4, h5⟩ := h
  refine ⟨h1, j, Nat.lt_succ_of_lt h2, h3, fun k h6 h7 => ?_, fun j' m' h6 h7 h8 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
    · exact h4 k h6 h9
    · exact hd
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
    · exact h5 j' m' h6 h9 h8
    · exact hr m' h8

/-- The state stands where the execution does before event `n`, in what context `c` asked and was answered since the
    last crash. -/
structure Answered (x : Execution) (c : Ctx) (n : Nat) (s : State) : Prop where
  asks : ∀ q, s.askedBy.count (c, q) = x.tally (evAsks c q) n
  heard : ∀ q, (s.heardBy c q).length = x.tally (evAnswers c q) n
  told : ∀ q m, newestReceived s c q = some m → x.Told c n q (toMessage m)
  silent : ∀ q, newestReceived s c q = none → ∀ j m, j < n → x.event j = some (.recv c m) → m.qid = q →
    ∃ k, j < k ∧ k < n ∧ x.Down k

namespace Answered

theorem openAsk (T : Answered x c n s) (h : x.WellFormed) (q : Nat) : Ref.openAsk s c q ↔ x.OpenAsk n c q := by
  rw [Ref.openAsk, Execution.OpenAsk, askCount_eq, recvCount_eq, h.tally ⟨rfl, rfl⟩, h.tally ⟨rfl, rfl⟩, T.asks,
    count_heard, T.heard]

theorem congr (T : Answered x c n s) (h1 : s'.received = s.received) (h2 : s'.askedBy = s.askedBy) :
    Answered x c n s' where
  asks := by rw [h2]; exact T.asks
  heard := by unfold State.heardBy; rw [h1]; exact T.heard
  told := by unfold newestReceived; rw [h1]; exact T.told
  silent := by unfold newestReceived; rw [h1]; exact T.silent

theorem empty (h1 : s.received = []) (h2 : s.askedBy = []) : Answered x c 0 s where
  asks _ := by rw [h2]; rfl
  heard _ := by unfold State.heardBy; rw [h1]; rfl
  told _ _ h := by unfold newestReceived at h; rw [h1] at h; cases h
  silent _ _ _ _ h := absurd h (Nat.not_lt_zero _)

theorem crash (hd : x.Down n) (h1 : s.received = []) (h2 : s.askedBy = []) : Answered x c (n + 1) s where
  asks _ := by rw [h2, Execution.tally, if_pos hd]; rfl
  heard _ := by unfold State.heardBy; rw [h1, Execution.tally, if_pos hd]; rfl
  told _ _ h := by unfold newestReceived at h; rw [h1] at h; cases h
  silent q _ j m h h3 _ := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h4 | rfl
    · exact ⟨n, h4, Nat.lt_succ_self n, hd⟩
    · rcases hd with hd | hd <;> cases hd.symm.trans h3

/-- An event that brings the context no answer. -/
theorem keep (T : Answered x c n s) (hd : ¬ x.Down n) (hr : ∀ m, x.event n ≠ some (.recv c m))
    (h1 : ∀ q, s'.heardBy c q = s.heardBy c q) (h2 : ∀ q, s'.askedBy.count (c, q) = x.tally (evAsks c q) (n + 1)) :
    Answered x c (n + 1) s' where
  asks := h2
  heard q := by
    rw [h1, Execution.tally, if_neg hd, if_neg fun h => by obtain ⟨m, h, -⟩ := evAnswers_iff.mp h; exact hr m h]
    exact T.heard q
  told q m h := (T.told q m (by rw [newest_heard, ← h1]; exact h)).next hd fun m' h2 => absurd h2 (hr m')
  silent q h j m h3 h4 h5 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h6 | rfl
    · obtain ⟨k, h7, h8, h9⟩ := T.silent q (by rw [newest_heard, ← h1]; exact h) j m h6 h4 h5
      exact ⟨k, h7, Nat.lt_succ_of_lt h8, h9⟩
    · exact absurd h4 (hr m)

/-- An event that is no ask and no answer of the context. -/
theorem next (T : Answered x c n s) (hd : ¬ x.Down n) (hr : ∀ m, x.event n ≠ some (.recv c m))
    (ha : ∀ q, x.event n ≠ some (.ask c q)) (h1 : ∀ q, s'.heardBy c q = s.heardBy c q)
    (h2 : ∀ q, s'.askedBy.count (c, q) = s.askedBy.count (c, q)) : Answered x c (n + 1) s' :=
  T.keep hd hr h1 fun q => by
    rw [h2, Execution.tally, if_neg hd, if_neg fun h => ha q (evAsks_iff.mp h)]
    exact T.asks q

theorem ask (T : Answered x c n s) {q : Nat} (he : x.event n = some (.ask c q)) (h1 : s'.received = s.received)
    (h2 : s'.askedBy = s.askedBy ++ [(c, q)]) : Answered x c (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  refine T.keep hd (fun m h => by cases he.symm.trans h) (fun q => by unfold State.heardBy; rw [h1]) fun q' => ?_
  rw [h2, Execution.tally, if_neg hd, List.count_append, T.asks, List.count_singleton]
  refine congrArg _ (if_congr ?_ rfl rfl)
  rw [he, evAsks_iff, beq_iff_eq]
  exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

theorem recv (T : Answered x c n s) {a : Msg} (he : x.event n = some (.recv c (toMessage a)))
    (h1 : s'.received = s.received ++ [(c, a)]) (h2 : s'.askedBy = s.askedBy) : Answered x c (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  have hH := heardBy_recv (s := s) (s' := s') h1 c
  have hN : ∀ q, newestReceived s' c q = if a.qid = q then some a else newestReceived s c q := fun q => by
    rw [newest_heard, hH]
    by_cases hq : a.qid = q
    · rw [if_pos ⟨rfl, hq⟩, if_pos hq, List.getLast?_append]
      rfl
    · rw [if_neg fun h => hq h.2, if_neg hq, List.append_nil]
      rfl
  refine ⟨fun q => ?_, fun q => ?_, fun q m h => ?_, fun q h j m h3 h4 h5 => ?_⟩
  · rw [h2, Execution.tally, if_neg hd, if_neg fun h => by cases he.symm.trans (evAsks_iff.mp h)]
    exact T.asks q
  · rw [hH, Execution.tally, if_neg hd, List.length_append, T.heard]
    refine congrArg _ ?_
    by_cases hq : a.qid = q
    · rw [if_pos ⟨rfl, hq⟩, if_pos (evAnswers_iff.mpr ⟨_, he, hq⟩)]
      rfl
    · rw [if_neg fun h => hq h.2, if_neg fun h => hq (by
        obtain ⟨m, h6, h7⟩ := evAnswers_iff.mp h
        cases he.symm.trans h6
        exact h7)]
      rfl
  · rw [hN] at h
    split at h
    · rename_i hq
      cases h
      exact ⟨hq, n, Nat.lt_succ_self n, he, fun k h5 h6 => absurd h6 (Nat.not_lt.mpr h5),
        fun j' m' h5 h6 => absurd h6 (Nat.not_lt.mpr h5)⟩
    · rename_i hq
      refine (T.told q m h).next hd fun m' h2 => ?_
      cases he.symm.trans h2
      exact hq
  · rw [hN] at h
    split at h
    · cases h
    · rename_i hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h6 | rfl
      · obtain ⟨k, h7, h8, h9⟩ := T.silent q h j m h6 h4 h5
        exact ⟨k, h7, Nat.lt_succ_of_lt h8, h9⟩
      · cases he.symm.trans h4
        exact absurd h5 hq

/-- The answer B takes is the one A takes. -/
theorem took (hwf : x.WellFormed) (M : Answered x c n s) {e : Ev} (he : x.event n = some e) (hc : e.ctx = c)
    (hh : e.ofHw = false) {q j : Nat} {m : Message} (h1 : x.event j = some (.recv c m)) (h2 : m.qid = q)
    (h3 : Hb x j n) (h4 : ¬ x.CrashBetween j n) (h5 : ∀ j' m', x.event j' = some (.recv c m') → m'.qid = q →
      Hb x j' n → ¬ x.CrashBetween j' n → j' = j ∨ Hb x j' j) :
    (newestReceived s c q).map toMessage = some m := by
  have hj := hwf.hbForward _ _ h3
  cases hn : newestReceived s c q with
  | none =>
    obtain ⟨k, h6, h7, h8⟩ := M.silent q hn j m hj h1 h2
    exact absurd ((hwf.crash_iff he).mpr ⟨k, h8, h6, h7⟩) h4
  | some a =>
    obtain ⟨h6, j₀, h7, h8, h9, h10⟩ := M.told q a hn
    rcases Nat.lt_trichotomy j₀ j with h | rfl | h
    · exact absurd h2 (h10 j m h hj h1)
    · cases h1.symm.trans h8; rfl
    · rcases h5 j₀ _ h8 h6 (hwf.hbSame h8 he (Eq.symm hc) rfl hh h7) (fun hb => by
        obtain ⟨k, h11, h12, h13⟩ := (hwf.crash_iff he).mp hb
        exact h9 k h12 h13 h11) with h' | h'
      · exact absurd h' (Nat.ne_of_gt h)
      · exact absurd (hwf.hbForward _ _ h') (Nat.lt_asymm h)

theorem tookNone (hwf : x.WellFormed) (M : Answered x c n s) {e : Ev} (he : x.event n = some e) (hc : e.ctx = c)
    (hh : e.ofHw = false) {q : Nat}
    (h1 : ∀ j m, x.event j = some (.recv c m) → m.qid = q → Hb x j n → x.CrashBetween j n) :
    newestReceived s c q = none := by
  cases hn : newestReceived s c q with
  | none => rfl
  | some a =>
    obtain ⟨h6, j₀, h7, h8, h9, -⟩ := M.told q a hn
    obtain ⟨k, h11, h12, h13⟩ := (hwf.crash_iff he).mp (h1 j₀ _ h8 h6 (hwf.hbSame h8 he (Eq.symm hc) rfl hh h7))
    exact (h9 k h12 h13 h11).elim

end Answered

end Gabbro.Core.Axiomatic
