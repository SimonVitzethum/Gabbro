module

public import Core.Trusted.Axiomatic.Control
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm

/-
  The open questions of B (`Execution.OpenAsk`): how the counts of asks and answers of one start grow event by
  event, and that they depend only on the events before the index and their order.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event asks question `q` for context `c`. -/
def evAsks (c q : Nat) : Option Ev → Bool
  | some (.ask c' q') => c' == c && q' == q
  | _ => false

/-- The event hands context `c` an answer to question `q`. -/
def evAnswers (c q : Nat) : Option Ev → Bool
  | some (.recv c' m) => c' == c && m.qid == q
  | _ => false

theorem evAsks_iff {c q : Nat} {e : Option Ev} : evAsks c q e = true ↔ e = some (.ask c q) := by
  constructor
  · intro h
    unfold evAsks at h
    split at h
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rw [h.1, h.2]
    · cases h
  · rintro rfl
    exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true c, beq_self_eq_true q⟩

theorem evAnswers_iff {c q : Nat} {e : Option Ev} :
    evAnswers c q e = true ↔ ∃ m, e = some (.recv c m) ∧ m.qid = q := by
  constructor
  · intro h
    unfold evAnswers at h
    split at h
    · rename_i c' m
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      exact ⟨m, by rw [h.1], h.2⟩
    · cases h
  · rintro ⟨m, rfl, h⟩
    exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true c, beq_iff_eq.mpr h⟩

variable {x y : Execution} {n m c q : Nat}

open Classical in
/-- The events before `n` of the start that runs there which `P` picks. -/
noncomputable def Execution.picked (x : Execution) (P : Option Ev → Bool) (n : Nat) : Nat :=
  (List.range n).countP fun k => P (x.event k) && !(decide (x.CutBefore k n))

theorem askCount_eq : x.askCount n c q = x.picked (evAsks c q) n := by
  refine List.countP_congr fun k _ => iff_of_eq (congrArg (· = true) ?_)
  cases x.event k with
  | none => rfl
  | some e => cases e <;> rfl

theorem recvCount_eq : x.recvCount n c q = x.picked (evAnswers c q) n := by
  refine List.countP_congr fun k _ => iff_of_eq (congrArg (· = true) ?_)
  cases x.event k with
  | none => rfl
  | some e => cases e <;> rfl

theorem picked_iff {P : Option Ev → Bool} {k : Nat} [Decidable (x.CutBefore k n)] :
    (P (x.event k) && !(decide (x.CutBefore k n))) = true ↔ P (x.event k) = true ∧ ¬ x.CutBefore k n := by
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

theorem picked_zero {P : Option Ev → Bool} : x.picked P 0 = 0 := rfl

/-- A map that keeps the picked events of one start apart and picked bounds the count. -/
theorem picked_le {P Q : Option Ev → Bool} (g : Nat → Nat)
    (hg : ∀ a b, a < n → b < n → P (x.event a) = true → P (x.event b) = true → g a = g b → a = b)
    (h : ∀ k, k < n → P (x.event k) = true → ¬ x.CutBefore k n →
      g k < m ∧ Q (y.event (g k)) = true ∧ ¬ y.CutBefore (g k) m) : x.picked P n ≤ y.picked Q m := by
  classical
  rw [Execution.picked, Execution.picked, List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (f := g)]
  have sel : ∀ {k}, k ∈ (List.range n).filter (fun k => P (x.event k) && !(decide (x.CutBefore k n))) →
      k < n ∧ P (x.event k) = true ∧ ¬ x.CutBefore k n := fun hk =>
    ⟨List.mem_range.mp (List.mem_filter.mp hk).1, picked_iff.mp (List.mem_filter.mp hk).2⟩
  refine (List.subperm_of_subset (List.Nodup.map_on (fun a ha b hb => ?_) (List.nodup_range.filter _)) ?_).length_le
  · exact hg a b (sel ha).1 (sel hb).1 (sel ha).2.1 (sel hb).2.1
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h1, h2⟩ := h a (sel ha).1 (sel ha).2.1 (sel ha).2.2
    exact List.mem_filter.mpr ⟨List.mem_range.mpr h1, picked_iff.mpr h2⟩

/-- The counts depend only on the events before the index and what cuts them off. -/
theorem picked_congr {P : Option Ev → Bool} (he : ∀ k, k < n → y.event k = x.event k)
    (hc : ∀ k, k < n → (y.CutBefore k n ↔ x.CutBefore k n)) : y.picked P n = x.picked P n := by
  classical
  refine List.countP_congr fun k hk => ?_
  have hk := List.mem_range.mp hk
  rw [picked_iff, picked_iff, he k hk, hc k hk]

theorem cutBefore_congr (he : ∀ k, k < n → y.event k = x.event k)
    (hh : ∀ j k, j < n → k < n → (Hb y j k ↔ Hb x j k)) {k : Nat} (hk : k < n) :
    y.CutBefore k n ↔ x.CutBefore k n :=
  exists_congr fun i => and_congr_right fun hi => by rw [he i hi, hh k i hk hi]

theorem openAsk_congr (he : ∀ k, k < n → y.event k = x.event k)
    (hh : ∀ j k, j < n → k < n → (Hb y j k ↔ Hb x j k)) : y.OpenAsk n c q ↔ x.OpenAsk n c q := by
  have h := fun k hk => cutBefore_congr he hh (k := k) hk
  rw [Execution.OpenAsk, Execution.OpenAsk, askCount_eq, askCount_eq, recvCount_eq, recvCount_eq,
    picked_congr he h, picked_congr he h]

/-- Where nothing crashes the count is over all events before the index. -/
theorem picked_plain {P : Option Ev → Bool} (h : ∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) :
    x.picked P n = (List.range n).countP fun k => P (x.event k) := by
  classical
  refine List.countP_congr fun k _ => ?_
  rw [picked_iff]
  exact and_iff_left fun ⟨i, _, h1, _⟩ => h1.elim (h i).1 (h i).2

/-- One more event that is no crash: the count grows where `P` picks it. -/
theorem picked_succ {P : Option Ev → Bool} (hf : ∀ i, Hb x n i → n < i)
    (hd : ¬ (x.event n = some .crash ∨ x.event n = some .crashWarm)) :
    x.picked P (n + 1) = x.picked P n + if P (x.event n) = true then 1 else 0 := by
  classical
  have h1 : ∀ k, x.CutBefore k (n + 1) ↔ x.CutBefore k n := fun k =>
    ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i, (Nat.lt_succ_iff_lt_or_eq.mp h1).resolve_right fun h => hd (h ▸ h2), h2, h3⟩,
      fun ⟨i, h1, h2⟩ => ⟨i, Nat.lt_succ_of_lt h1, h2⟩⟩
  have h2 : ¬ x.CutBefore n (n + 1) := fun h => by
    obtain ⟨i, h3, _, h4⟩ := (h1 n).mp h
    exact Nat.lt_asymm h3 (hf i h4)
  rw [Execution.picked, List.range_succ, List.countP_append, List.countP_singleton]
  refine congrArg₂ (· + ·) (List.countP_congr fun k _ => ?_) (if_congr ?_ rfl rfl)
  · rw [picked_iff, picked_iff, h1]
  · rw [picked_iff]
    exact and_iff_left h2

/-- A crash starts the counts anew. -/
theorem picked_crash {P : Option Ev → Bool} (hP : P (some .crash) = false ∧ P (some .crashWarm) = false)
    (hd : x.event n = some .crash ∨ x.event n = some .crashWarm) (hh : ∀ k, k < n → Hb x k n) :
    x.picked P (n + 1) = 0 := by
  classical
  refine List.countP_eq_zero.mpr fun k hk h => ?_
  obtain ⟨h1, h2⟩ := picked_iff.mp h
  rcases Nat.lt_succ_iff_lt_or_eq.mp (List.mem_range.mp hk) with hk | rfl
  · exact h2 ⟨n, Nat.lt_succ_self n, hd, hh k hk⟩
  · rcases hd with hd | hd <;> rw [hd] at h1
    · exact absurd (hP.1.symm.trans h1) Bool.false_ne_true
    · exact absurd (hP.2.symm.trans h1) Bool.false_ne_true

/-- At an event of a well-formed execution, a crash after `k` before it is a crash between. -/
theorem Execution.WellFormed.cutBefore (h : x.WellFormed) {k : Nat} (hn : n < x.size) :
    x.CutBefore k n ↔ x.CrashBetween k n :=
  ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i, h2, h3, h.crashOut i n h2 (Option.isSome_iff_exists.mp ((h.domain n).mpr hn)) h1⟩,
    fun ⟨i, h1, h2, h3⟩ => ⟨i, h.hbForward _ _ h3, h1, h2⟩⟩

/-- A question that was asked in this start and is not open has an answer of this start. -/
theorem answered_of_closed (h : ¬ x.OpenAsk n c q) {i : Nat} (hi : i < n) (ha : x.event i = some (.ask c q))
    (hc : ¬ x.CutBefore i n) : ∃ j m, j < n ∧ x.event j = some (.recv c m) ∧ m.qid = q ∧ ¬ x.CutBefore j n := by
  classical
  have h1 : 0 < x.askCount n c q := by
    rw [askCount_eq]
    exact List.countP_pos_iff.mpr ⟨i, List.mem_range.mpr hi, picked_iff.mpr ⟨evAsks_iff.mpr ha, hc⟩⟩
  have h2 := Nat.lt_of_lt_of_le h1 (Nat.le_of_not_lt h)
  rw [recvCount_eq] at h2
  obtain ⟨j, h3, h4⟩ := List.countP_pos_iff.mp h2
  obtain ⟨h5, h6⟩ := picked_iff.mp h4
  obtain ⟨m, h7, h8⟩ := evAnswers_iff.mp h5
  exact ⟨j, m, List.mem_range.mp h3, h7, h8, h6⟩

/-- An open question was asked in this start. -/
theorem Execution.OpenAsk.asked (h : x.OpenAsk n c q) :
    ∃ i, i < n ∧ x.event i = some (.ask c q) ∧ ¬ x.CutBefore i n := by
  classical
  have h1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  rw [askCount_eq] at h1
  obtain ⟨i, h2, h3⟩ := List.countP_pos_iff.mp h1
  obtain ⟨h4, h5⟩ := picked_iff.mp h3
  exact ⟨i, List.mem_range.mp h2, evAsks_iff.mp h4, h5⟩

end Gabbro.Core.Axiomatic
