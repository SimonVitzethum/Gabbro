module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Axiomatic.OfEvents
public import Mathlib.Data.List.Sort

/-
  The thread of a context as a function of the list of events (`threadOf`): what `ThreadIsC` with quiet ticks dropped
  names, over any prefix. Two executions do the same in the contexts of the program (`SameThreadsInside`) when these
  lists are equal.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- `SameThreadsComm` for the contexts of the program: each does the same in `x` and in `y`. What outside parties see of
    each other is not compared. -/
def SameThreadsInside (outside : Ctx → Bool) (x y : Execution) : Prop :=
  ∀ c es es', outside c = false → x.ThreadIsC Ev.untimed c es → y.ThreadIsC Ev.untimed c es' →
    es.filter (fun e => !e.quietTick) = es'.filter (fun e => !e.quietTick)

/-- The event belongs to the thread of `c`. -/
def Ev.inThread (c : Ctx) : Ev → Bool
  | .crash => true
  | .crashWarm => true
  | e => !e.timing && (decide (e.ctx = c) && !e.ofHw)

variable {c : Ctx} {e e' : Ev}

theorem Ev.inThread_iff : e.inThread c = true ↔
    e.timing = false ∧ (e = .crash ∨ e = .crashWarm ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  have main : e ≠ .crash → e ≠ .crashWarm → ((!e.timing && (decide (e.ctx = c) && !e.ofHw)) = true ↔
      e.timing = false ∧ (e = .crash ∨ e = .crashWarm ∨ (e.ctx = c ∧ e.ofHw = false))) := fun h1 h2 => by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨fun ⟨h3, h4⟩ => ⟨h3, .inr (.inr h4)⟩, fun ⟨h3, h4⟩ => ⟨h3, (h4.resolve_left h1).resolve_left h2⟩⟩
  unfold Ev.inThread
  split
  · exact ⟨fun _ => ⟨rfl, .inl rfl⟩, fun _ => rfl⟩
  · exact ⟨fun _ => ⟨rfl, .inr (.inl rfl)⟩, fun _ => rfl⟩
  · exact main (by assumption) (by assumption)

theorem Ev.inThread_untimed (c : Ctx) (e : Ev) : e.untimed.inThread c = e.inThread c := by cases e <;> rfl

theorem Ev.quietTick_untimed (e : Ev) : e.untimed.quietTick = e.quietTick := by
  cases e with
  | tick _ _ r => cases r <;> rfl
  | _ => rfl

/-- The thread of `c` in a list of events, without quiet ticks. -/
def threadOf (c : Ctx) (L : List Ev) : List Ev :=
  ((L.filter (Ev.inThread c)).map Ev.untimed).filter fun e => !e.quietTick

theorem threadOf_append (c : Ctx) (L L' : List Ev) : threadOf c (L ++ L') = threadOf c L ++ threadOf c L' := by
  unfold threadOf
  rw [List.filter_append, List.map_append, List.filter_append]

/-- An event no thread of `c` shows. -/
theorem threadOf_nil (h : e.inThread c = false ∨ e.quietTick = true) : threadOf c [e] = [] := by
  unfold threadOf
  rw [List.filter_cons]
  split
  · rename_i h'
    rcases h with h | h
    · rw [h] at h'; cases h'
    · rw [List.filter_nil, List.map_singleton, List.filter_cons, Ev.quietTick_untimed, h]
      rfl
  · rfl

theorem threadOf_untimed (h : e.untimed = e'.untimed) : threadOf c [e] = threadOf c [e'] := by
  have h1 : e.inThread c = e'.inThread c := by rw [← Ev.inThread_untimed, h, Ev.inThread_untimed]
  unfold threadOf
  rw [List.filter_cons, List.filter_cons, h1]
  split
  · rw [List.filter_nil, List.map_singleton, List.map_singleton, h]
  · rfl

/-- The events before index `n`. -/
def Execution.eventsTo (x : Execution) (n : Nat) : List Ev := (List.range n).filterMap x.event

theorem Execution.eventsTo_succ (x : Execution) {n : Nat} (h : x.event n = some e) :
    x.eventsTo (n + 1) = x.eventsTo n ++ [e] := by
  unfold Execution.eventsTo
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons_some h, List.filterMap_nil]

theorem Execution.eventsTo_none (x : Execution) {n : Nat} (h : x.event n = none) :
    x.eventsTo (n + 1) = x.eventsTo n := by
  unfold Execution.eventsTo
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons_none h, List.filterMap_nil, List.append_nil]

theorem map_events (ev : Nat → Option Ev) (q : Ev → Bool) (f : Ev → Ev) : ∀ js : List Nat,
    (js.filter fun i => (ev i).any q).map (fun i => (ev i).map f) = (((js.filterMap ev).filter q).map f).map some
  | [] => rfl
  | j :: js => by
    have ih := map_events ev q f js
    cases h : ev j with
    | none =>
      rw [List.filterMap_cons_none h, List.filter_cons, h]
      exact ih
    | some e =>
      rw [List.filterMap_cons_some h, List.filter_cons, List.filter_cons, h]
      show List.map _ (if q e = true then _ else _) = _
      split
      · rw [List.map_cons, List.map_cons, List.map_cons, ih, h]
        rfl
      · exact ih

theorem Execution.ThreadIsC.eq {x : Execution} {es : List Ev} (h : x.ThreadIsC Ev.untimed c es)
    (hs : ∀ i e, x.event i = some e → i < x.size) :
    es.filter (fun e => !e.quietTick) = threadOf c (x.eventsTo x.size) := by
  obtain ⟨is, h1, h2, h3⟩ := h
  have : is = (List.range x.size).filter fun i => (x.event i).any (Ev.inThread c) := by
    refine h1.eq_of_mem_iff (List.pairwise_lt_range.filter _) fun i => (h2 i).trans ?_
    rw [List.mem_filter, List.mem_range, Option.any_eq_true]
    exact ⟨fun ⟨e, h4, h5⟩ => ⟨hs i e h4, e, h4, Ev.inThread_iff.mpr h5⟩,
      fun ⟨_, e, h4, h5⟩ => ⟨e, h4, Ev.inThread_iff.mp h5⟩⟩
  rw [this, map_events] at h3
  unfold threadOf
  rw [← List.map_injective_iff.mpr (Option.some_injective _) h3]
  rfl

theorem events_get : ∀ L : List Ev, (List.range L.length).filterMap (fun i => L[i]?) = L
  | [] => rfl
  | e :: L => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons_some (f := fun i => (e :: L)[i]?) (b := e) rfl,
      List.filterMap_map]
    exact congrArg _ (events_get L)

/-- An execution and one made of a list of events do the same in the program when their threads are equal. -/
theorem SameThreadsInside.of {x : Execution} {L : List Ev} {outside : Ctx → Bool} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} (hs : ∀ i e, x.event i = some e → i < x.size)
    (h : ∀ c, outside c = false → threadOf c L = threadOf c (x.eventsTo x.size)) :
    SameThreadsInside outside x (Execution.ofList L dom dur) := fun c es es' hc h1 h2 => by
  rw [h1.eq hs, h2.eq fun i e he => (List.getElem?_eq_some_iff.mp he).1, ← h c hc]
  exact congrArg _ (events_get L).symm

end Gabbro.Core.Axiomatic
