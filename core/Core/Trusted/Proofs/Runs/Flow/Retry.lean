module

public import Core.Trusted.Proofs.AB.Agree.Ask
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Axiomatic.Control

/-
  A question asked again after a timeout. A context asks a question only once until it is answered (`AskOnceRun`,
  `AskOnce`), so a retry asks a question of its own, as a request carries a number of its own: then the leg holds
  however many attempts stay unanswered. Asking the very same question again before an answer breaks it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A run in which every attempt asks a question its context did not ask before keeps the leg on A. -/
theorem askOnceRun_of_fresh {dom : Ctx → Domain} {dR : Option (Nat × Nat)} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (h : ∀ (i j : Nat) (c : Ctx) (q : Nat), i < j → run[i]? = some (.ask c q) → run[j]? ≠ some (.ask c q)) :
    AskOnceRun (State.empty dom dR) run := by
  intro k st hk
  cases st with
  | ask c q =>
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    have hno : (c, q) ∉ ((State.empty dom dR).after (run.take k)).askedBy := fun hm => by
      obtain ⟨i, hi, hr, -⟩ := AB.askedBy_from dom run hres k (Nat.le_of_lt hkl) c q hm
      exact h i k c q hi hr hk
    change List.count _ _ ≤ _
    rw [List.count_eq_zero.mpr hno]
    exact Nat.zero_le _
  | _ => trivial

/-- Asking the same question again while no answer to it has come breaks the leg on A. -/
theorem askAgain_refused {init : State} {run : Run} {k : Nat} {c : Ctx} {q : Nat} (hk : run[k]? = some (.ask c q))
    (ha : (c, q) ∈ (init.after (run.take k)).askedBy)
    (hr : ∀ p ∈ (init.after (run.take k)).received, p.1 = c → p.2.qid ≠ q) : ¬ AskOnceRun init run := fun h => by
  have h1 : List.count _ _ ≤ List.countP _ _ := h k _ hk
  rw [List.countP_eq_zero.mpr fun p hp hb => by
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact hr p hp hb.1 hb.2] at h1
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr ha) h1)

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

/-- The same over B. -/
theorem askOnce_of_fresh {x : Execution}
    (h : ∀ i j c q, i < j → x.event i = some (.ask c q) → x.event j ≠ some (.ask c q)) : AskOnce x := by
  intro j c q hj
  have h0 : x.askCount j c q = 0 := by
    unfold Execution.askCount
    refine List.countP_eq_zero.mpr fun k hk hb => ?_
    split at hb
    · next c' q' he =>
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hb
      exact h k j _ _ (List.mem_range.mp hk) he hj
    · cases hb
  rw [h0]
  exact Nat.zero_le _

open Classical in
theorem askAgain_refusedB {x : Execution} {i j : Nat} {c q : Nat} (hij : i < j) (hi : x.event i = some (.ask c q))
    (hj : x.event j = some (.ask c q)) (hc : ¬ x.CrashBetween i j)
    (hr : ∀ k m, k < j → x.event k = some (.recv c m) → m.qid ≠ q) : ¬ AskOnce x := fun h => by
  have h1 := h j c q hj
  have h0 : x.recvCount j c q = 0 := by
    unfold Execution.recvCount
    refine List.countP_eq_zero.mpr fun k hk hb => ?_
    split at hb
    · next c' m he =>
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
      obtain ⟨⟨rfl, hq⟩, -⟩ := hb
      exact hr k m (List.mem_range.mp hk) he hq
    · cases hb
  have h2 : 0 < x.askCount j c q := by
    unfold Execution.askCount
    refine List.countP_pos_iff.mpr ⟨i, List.mem_range.mpr hij, ?_⟩
    rw [hi]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true c, beq_self_eq_true q⟩,
      by rw [decide_eq_false hc]; rfl⟩
  omega

end Gabbro.Core.Axiomatic
