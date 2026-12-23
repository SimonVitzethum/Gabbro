module

public import Core.Trusted.Axiomatic.Timing

/- The steps a clock of B goes by, one event at a time: a crash begins them anew and counts a start, every other
   event adds its tick, if it has one that counts. So they agree on executions that agree on ticks and crashes, and
   without a crash they only grow. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {q q' : Ctx × Nat → Nat → Bool} {i j : Nat}

/-- Event `k` is a crash, a cold or a warm one. -/
def Execution.crashAt (x : Execution) (k : Nat) : Bool := (x.event k).any fun e => e matches .crash | .crashWarm

/-- The tick of event `j`, if it has one. -/
def Execution.tickAt (x : Execution) (j : Nat) : Option (Ctx × Nat) := (x.event j).bind Ev.tickOf

/-- The ticks before event `i` with no crash in between that `q` keeps. -/
def Execution.ticksBy (x : Execution) (q : Ctx × Nat → Nat → Bool) (i : Nat) : List (Ctx × Nat) :=
  ((List.range i).filter fun j => (List.range i).all fun k => decide (k ≤ j) || !x.crashAt k).filterMap fun j =>
    (x.tickAt j).filter fun p => q p j

/-- The steps of a clock are the ticks its domain counts. -/
theorem clockTicks_eq (x : Execution) (isolated : Nat → Bool) (c i : Nat) : x.clockTicks isolated c i =
    x.ticksBy (fun p j => !isolated (x.domainAtDet c i) || x.domainAtDet p.1 j == x.domainAtDet c i) i := rfl

theorem crashAt_iff : x.crashAt i = true ↔ x.event i = some .crash ∨ x.event i = some .crashWarm := by
  unfold Execution.crashAt
  cases x.event i with
  | none => exact ⟨nofun, fun h => (h.elim nofun nofun)⟩
  | some e =>
    cases e with
    | crash => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | crashWarm => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    | _ => exact ⟨nofun, fun h => (h.elim nofun nofun)⟩

theorem crashAt_false (h1 : x.event i ≠ some .crash) (h2 : x.event i ≠ some .crashWarm) : x.crashAt i = false := by
  cases h : x.crashAt i with
  | false => rfl
  | true => exact ((crashAt_iff.mp h).elim h1 h2).elim

theorem ticksBy_succ_crash (h : x.crashAt i = true) : x.ticksBy q (i + 1) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun j hj => ?_
  obtain ⟨hj1, hall⟩ := List.mem_filter.mp hj
  have h1 := List.all_eq_true.mp hall i List.self_mem_range_succ
  rw [h, Bool.not_true, Bool.or_false] at h1
  rw [decide_eq_true_eq] at h1
  have h2 : j = i := Nat.le_antisymm (Nat.le_of_lt_succ (List.mem_range.mp hj1)) h1
  have h3 : x.tickAt j = none := by
    unfold Execution.tickAt
    rcases crashAt_iff.mp h with h4 | h4 <;> rw [h2, h4] <;> rfl
  rw [h3]
  rfl

theorem ticksBy_succ (h : x.crashAt i = false) :
    x.ticksBy q (i + 1) = x.ticksBy q i ++ ((x.tickAt i).filter fun p => q p i).toList := by
  unfold Execution.ticksBy
  rw [List.range_succ, List.filter_append, List.filterMap_append]
  have h1 : ((List.range i).filter fun j => (List.range i ++ [i]).all fun k => decide (k ≤ j) || !x.crashAt k) =
      (List.range i).filter fun j => (List.range i).all fun k => decide (k ≤ j) || !x.crashAt k :=
    List.filter_congr fun j _ => by
      rw [List.all_append, List.all_cons, List.all_nil, h, Bool.not_false, Bool.or_true, Bool.and_true, Bool.and_true]
  have h2 : ([i].filter fun j => (List.range i ++ [i]).all fun k => decide (k ≤ j) || !x.crashAt k) = [i] :=
    List.filter_cons_of_pos (List.all_eq_true.mpr fun k hk => by
      have h3 : k ≤ i := by
        rcases List.mem_append.mp hk with h4 | h4
        · exact Nat.le_of_lt (List.mem_range.mp h4)
        · exact Nat.le_of_eq (List.mem_singleton.mp h4)
      rw [decide_eq_true h3, Bool.true_or])
  rw [h1, h2]
  congr 1

theorem startNo_succ : x.startNo (i + 1) = x.startNo i + if x.crashAt i then 1 else 0 := by
  show ((List.range (i + 1)).filter fun k => x.crashAt k).length = ((List.range i).filter fun k => x.crashAt k).length
      + _
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  cases h : x.crashAt i with
  | true => rw [List.filter_cons_of_pos h]; rfl
  | false => rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]; rfl

/-- Two executions with the same ticks, of which the clocks count the same, and the same crashes below `i`. -/
theorem ticksBy_congr (ht : ∀ k, k < i → y.tickAt k = x.tickAt k) (hc : ∀ k, k < i → y.crashAt k = x.crashAt k)
    (hq : ∀ k p, k < i → x.tickAt k = some p → q' p k = q p k) : y.ticksBy q' i = x.ticksBy q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih (fun k hk => ht k (Nat.lt_succ_of_lt hk)) (fun k hk => hc k (Nat.lt_succ_of_lt hk))
      fun k p hk => hq k p (Nat.lt_succ_of_lt hk)
    cases h : x.crashAt i with
    | true => rw [ticksBy_succ_crash h, ticksBy_succ_crash ((hc i (Nat.lt_succ_self i)).trans h)]
    | false =>
      rw [ticksBy_succ h, ticksBy_succ ((hc i (Nat.lt_succ_self i)).trans h), h1, ht i (Nat.lt_succ_self i)]
      congr 2
      cases h2 : x.tickAt i with
      | none => rfl
      | some p =>
        show (if q' p i then some p else none) = if q p i then some p else none
        rw [hq i p (Nat.lt_succ_self i) h2]

theorem startNo_congr (hc : ∀ k, k < i → y.crashAt k = x.crashAt k) : y.startNo i = x.startNo i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [startNo_succ, startNo_succ, ih fun k hk => hc k (Nat.lt_succ_of_lt hk), hc i (Nat.lt_succ_self i)]

/-- Without a crash the steps of a clock only grow, in the same start. -/
theorem ticksBy_grow (hij : i ≤ j) (h : ∀ k, i ≤ k → k < j → x.crashAt k = false) :
    (∃ ext, x.ticksBy q j = x.ticksBy q i ++ ext) ∧ x.startNo j = x.startNo i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => exact ⟨⟨[], (List.append_nil _).symm⟩, rfl⟩
  | succ n ih =>
    obtain ⟨⟨ext, he⟩, hs⟩ := ih (Nat.le_add_right i n) fun k h1 h2 => h k h1 (Nat.lt_succ_of_lt h2)
    have h1 := h (i + n) (Nat.le_add_right i n) (Nat.lt_succ_self _)
    refine ⟨⟨ext ++ ((x.tickAt (i + n)).filter fun p => q p (i + n)).toList, ?_⟩, ?_⟩
    · rw [← Nat.add_assoc, ticksBy_succ h1, he, List.append_assoc]
    · rw [← Nat.add_assoc, startNo_succ, h1, hs]
      rfl

end Gabbro.Core.Axiomatic
