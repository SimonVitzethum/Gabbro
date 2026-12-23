module

public import Core.Trusted.Proofs.Platform.SeenCall

/-!
  What a scripted run shows: its trace and its outputs step by step, no crash, no access of the outside.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Taking while a condition holds of every element takes all. -/
theorem takeWhile_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, if_pos (h a List.mem_cons_self), takeWhile_all fun b hb => h b (List.mem_cons_of_mem _ hb)]

namespace Play

variable {P : Play} {img : SImage} {os : Os} {hw : SHw}

theorem mem_hist {d n : Nat} {c : SChoice} (h : c ∈ P.hist os hw d n) : ∃ i, i < n ∧ c = P.mv os hw d i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, rfl⟩

/-- No step of a script is a fault. -/
theorem beforeHw (d n : Nat) : beforeHwS (P.hist os hw d n) = P.hist os hw d n := by
  refine takeWhile_all fun c hc => ?_
  obtain ⟨i, -, rfl⟩ := mem_hist hc
  simp only [mv]
  cases P.act d i <;> rfl

namespace Fits

variable (F : P.Fits img os hw)

include F

/-- The trace of a script. -/
theorem trace (d : Nat) : ∀ n, traceOf os (P.hist os hw d n) = (List.range n).filterMap fun i =>
    ((P.path os hw d i).event (P.act d i)).map fun e => ((P.path os hw d i).state os, e)
  | 0 => rfl
  | n + 1 => by
    rw [hist_succ, traceOf_snoc, trace d n, List.range_succ, List.filterMap_append, F.last]
    refine congrArg (_ ++ ·) ?_
    simp only [mv, List.filterMap_cons, List.filterMap_nil]
    cases (P.path os hw d n).event (P.act d n) <;> rfl

theorem mem_trace {d n : Nat} {s : SState} {e : SEv} : (s, e) ∈ traceOf os (P.hist os hw d n) ↔
    ∃ i, i < n ∧ (P.path os hw d i).event (P.act d i) = some e ∧ (P.path os hw d i).state os = s := by
  rw [F.trace, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨e', he', h'⟩ := Option.map_eq_some_iff.1 h
    cases h'
    exact ⟨i, List.mem_range.1 hi, he', rfl⟩
  · rintro ⟨i, hi, he, rfl⟩
    exact ⟨i, List.mem_range.2 hi, by rw [he]; rfl⟩

/-- The outputs of a script. -/
theorem outs (d : Nat) : ∀ n, outsS img os (P.hist os hw d n) = (List.range n).filterMap fun i =>
    outOf img ((P.path os hw d i).state os) (P.mv os hw d i)
  | 0 => rfl
  | n + 1 => by
    rw [hist_succ, outsS_snoc, outs d n, List.range_succ, List.filterMap_append, F.last]
    refine congrArg (_ ++ ·) ?_
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases outOf img ((P.path os hw d n).state os) (P.mv os hw d n) <;> rfl

/-- The outside does nothing in a script. -/
theorem keeps (d n : Nat) (conf : Nat → Bool) : OutsideKeeps (traceOf os (P.hist os hw d n)) img hw conf := by
  constructor <;> intro i s party a <;> [intro v h; intro h] <;>
    obtain ⟨j, -, he, -⟩ := F.mem_trace.1 (List.mem_of_getElem? h) <;>
    cases ha : P.act d j <;> rw [ha] at he <;> cases he

/-- What the adversary picks after a history of the script is a step of the script. -/
theorem picks {d : Nat} (hd : d < P.ws.length) (n : Nat) :
    ∃ e, e < P.ws.length ∧ P.adv os hw (P.hist os hw d n) = P.mv os hw e n ∧ (n ≠ P.R → e = d) := by
  by_cases h : n = P.R
  · exact ⟨0, (F.zero _ rfl).1, F.adv_before (Nat.le_of_eq h), fun h' => absurd h h'⟩
  · exact ⟨d, hd, F.adv_other h, fun _ => rfl⟩

/-- It is valid. -/
theorem validSF : ValidSF img os hw (P.adv os hw) := F.valid fun d n _ => F.keeps d n _

end Fits

end Play

end Gabbro.Core.S
