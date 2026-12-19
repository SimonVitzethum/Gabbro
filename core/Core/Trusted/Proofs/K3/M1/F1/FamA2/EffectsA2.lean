module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The start of an event in a list execution (assignment K3-W1a, determinism): every
  happens-before edge of a list execution goes forward, so the start of an event is the
  number of crashes before it.
-/

/-- An event is a crash. -/
def f1IsCrash : Ev → Bool
  | .crash => true
  | _ => false

/-- A non-crash event is not a crash. -/
theorem f1IsCrash_ne {e : Ev} (h : e ≠ .crash) : f1IsCrash e = false := by
  cases e <;> first | exact absurd rfl h | rfl

/-- An event is a crash, optionally. -/
def f1IsCrashOpt : Option Ev → Bool
  | some e => f1IsCrash e
  | none => false

/-- The number of crashes strictly before index `i` of an event list. -/
def f1CrashesBefore (evs : List Ev) (i : Nat) : Nat :=
  ((List.range i).filter (fun k => f1IsCrashOpt (evs[k]?))).length

/-- Every happens-before edge of a list execution goes forward in the index order. -/
theorem f1_hb_lt_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {a b : Nat} (h : Hb (Execution.ofList evs dom dur) a b) : a < b := by
  induction h with
  | po h => exact h.1
  | sw h =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ | hh |
      ⟨_, _, _, _, hij, -, -, -, -⟩ | ⟨_, _, _, _, hij⟩ | ⟨hij, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hij, -⟩ | ⟨_, _, _, _, _, _, _, _, hij, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ | hdrain
    · exact hij
    · exact hh.1
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · obtain ⟨h', e', l', hnew, -⟩ := hdrain
      exact hnew.2.2.2.1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- The start of an event of a list execution is the number of crashes before it. -/
theorem f1_startOf_ofList {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {i : Nat} (hi : evs[i]? ≠ none) :
    (Execution.ofList evs dom dur).startOf i = f1CrashesBefore evs i := by
  classical
  have hsize : i < evs.length := by
    by_contra hle
    have hle2 : evs.length ≤ i := by omega
    exact hi (List.getElem?_eq_none_iff.mpr hle2)
  obtain ⟨ei, hei⟩ : ∃ e, evs[i]? = some e := by
    cases hgi : evs[i]? with
    | none => exact absurd hgi hi
    | some e => exact ⟨e, rfl⟩
  have hpred : ∀ k ∈ List.range evs.length,
      decide (evs[k]? = some .crash ∧
        Hb (Execution.ofList evs dom dur) k i) =
      decide (evs[k]? = some .crash ∧ k < i) := by
    intro k _
    by_cases hc : evs[k]? = some .crash
    · by_cases hki : k < i
      · have hb : Hb (Execution.ofList evs dom dur) k i := by
          apply Hb.sw
          exact Or.inr (Or.inl ⟨hki, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨hc, ei, hei⟩)))))))⟩)
        simp only [decide_eq_decide]
        exact ⟨fun _ => ⟨hc, hki⟩, fun _ => ⟨hc, hb⟩⟩
      · simp only [decide_eq_decide]
        exact ⟨fun h => (hki (f1_hb_lt_ofList h.2)).elim, fun h => (hki h.2).elim⟩
    · simp only [decide_eq_decide]
      exact ⟨fun h => absurd h.1 hc, fun h => absurd h.1 hc⟩
  have hsplit : (List.range evs.length).filter
        (fun k => decide (evs[k]? = some .crash ∧ k < i)) =
      (List.range i).filter (fun k => f1IsCrashOpt (evs[k]?)) := by
    have hlen : evs.length = i + (evs.length - i) := by omega
    conv_lhs => rw [hlen, List.range_add]
    rw [List.filter_append]
    have h1 : (List.range i).filter (fun k => decide (evs[k]? = some .crash ∧ k < i)) =
        (List.range i).filter (fun k => f1IsCrashOpt (evs[k]?)) := by
      apply List.filter_congr
      intro k hk
      simp only [List.mem_range] at hk
      cases hgi : evs[k]? with
      | none => simp only [hgi, f1IsCrashOpt, reduceCtorEq, false_and, decide_false]
      | some e =>
        cases e <;> simp only [hgi, f1IsCrashOpt, f1IsCrash, Option.some.injEq, reduceCtorEq,
          eq_self_iff_true, decide_true, decide_false, hk, and_true, true_and]
    rw [h1]
    have h2 : ((List.range (evs.length - i)).map (fun x => i + x)).filter
        (fun k => decide (evs[k]? = some .crash ∧ k < i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk hktrue
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨j, -, rfl⟩ := hk
      simp only [decide_eq_true_eq] at hktrue
      exact absurd hktrue.2 (by omega)
    rw [h2, List.append_nil]
  show ((List.range evs.length).filter (fun k => decide (evs[k]? = some .crash ∧
      Hb (Execution.ofList evs dom dur) k i))).length = _
  rw [List.filter_congr hpred]
  exact congrArg List.length hsplit

/-- Filtering commutes with mapping. -/
theorem f1_filter_map_comm {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).filter p = (l.filter (fun a => p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hpa : p (f a) <;> simp only [hpa, List.map_cons, List.filter_cons, ↓reduceIte,
      Bool.false_eq_true, ite_false, ih, List.nil_append, List.cons_append]

/-- Crashes before an index in an appended list split at the join. -/
theorem f1CrashesBefore_append (pre l : List Ev) (j : Nat) :
    f1CrashesBefore (pre ++ l) (pre.length + j) =
      f1CrashesBefore pre pre.length + f1CrashesBefore l j := by
  unfold f1CrashesBefore
  rw [List.range_add, List.filter_append, List.length_append]
  have hmap : ((List.range j).map (fun x => pre.length + x)).filter
        (fun k => f1IsCrashOpt ((pre ++ l)[k]?)) =
      ((List.range j).filter (fun k => f1IsCrashOpt (l[k]?))).map
        (fun x => pre.length + x) := by
    rw [f1_filter_map_comm]
    congr 1
    apply List.filter_congr
    intro k _
    simp only [Function.comp_apply, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  rw [hmap, List.length_map]
  congr 1
  congr 1
  apply List.filter_congr
  intro k hk
  simp only [List.mem_range] at hk
  simp only [List.getElem?_append_left hk]

/-- Crashes before an index in a cons list. -/
theorem f1CrashesBefore_cons (e : Ev) (l : List Ev) (i : Nat) :
    f1CrashesBefore (e :: l) (i + 1) =
      (if f1IsCrash e then 1 else 0) + f1CrashesBefore l i := by
  have h := f1CrashesBefore_append [e] l i
  rw [show ([e] ++ l) = e :: l from rfl] at h
  simp only [List.length_singleton] at h
  rw [Nat.add_comm i 1]
  rw [h]
  congr 1
  cases hfc : f1IsCrash e <;>
    simp only [f1CrashesBefore, hfc, List.range_one, List.filter_cons, List.filter_nil,
      List.length_cons, List.length_nil, List.getElem?_cons_zero, f1IsCrashOpt, ↓reduceIte,
      Bool.false_eq_true, ite_true, ite_false]


end Gabbro.Core.Goal.M1.FamA
