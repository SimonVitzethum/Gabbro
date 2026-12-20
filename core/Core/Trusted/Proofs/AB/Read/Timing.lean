module

public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Axiomatic.Timing

/-
  The timing of an execution from one event to the next: the state of a timing cell changes only at a touch,
  a transient run or a touch of the outside, and the timeline grows only at a tick. A step of a run of A that
  is not a step of timing reads as an event that changes neither.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem uarchAt_zero (x : Execution) (cell : Nat) : x.uarchAt 0 cell = x.ua0 cell := rfl

theorem uarchAt_succ (x : Execution) (j cell : Nat) :
    x.uarchAt (j + 1) cell =
      ((x.event j).bind Ev.setsCell).elim (x.uarchAt j cell) fun p => if p.1 = cell then p.2 else x.uarchAt j cell := by
  unfold Execution.uarchAt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem uarchAt_succ_none {x : Execution} {j : Nat} {e : Ev} (he : x.event j = some e) (hn : e.setsCell = none)
    (cell : Nat) : x.uarchAt (j + 1) cell = x.uarchAt j cell := by
  rw [uarchAt_succ, he, Option.bind_some, hn]
  rfl

theorem uarchAt_succ_some {x : Execution} {j : Nat} {e : Ev} {cl w : Nat} (he : x.event j = some e)
    (hs : e.setsCell = some (cl, w)) (cell : Nat) :
    x.uarchAt (j + 1) cell = if cl = cell then w else x.uarchAt j cell := by
  rw [uarchAt_succ, he, Option.bind_some, hs]
  rfl

theorem filterMap_single {α β : Type} (f : α → Option β) (a : α) : [a].filterMap f = (f a).toList := by
  cases h : f a with
  | none => rw [List.filterMap_cons_none h]; rfl
  | some b => rw [List.filterMap_cons_some h]; rfl

theorem timelineBefore_succ (x : Execution) (j : Nat) :
    x.timelineBefore (j + 1) = x.timelineBefore j ++
      ((match x.event j with
        | some (.clockJump c d) => some (c, d)
        | ev => ev.bind Ev.tickOf)).toList := by
  unfold Execution.timelineBefore
  rw [List.range_succ, List.filterMap_append, filterMap_single]
  rfl

theorem timelineBefore_succ_none {x : Execution} {j : Nat} {e : Ev} (he : x.event j = some e)
    (hn : e.tickOf = none) (hc : ∀ c d, e ≠ .clockJump c d) :
    x.timelineBefore (j + 1) = x.timelineBefore j := by
  rw [timelineBefore_succ, he]
  cases e with
  | clockJump c d => exact (hc c d rfl).elim
  | _ => simp only [Option.bind_some, hn, Option.toList_none, List.append_nil]

theorem timelineBefore_succ_clockJump {x : Execution} {j : Nat} {c : Ctx} {d : Nat}
    (he : x.event j = some (.clockJump c d)) :
    x.timelineBefore (j + 1) = x.timelineBefore j ++ [(c, d)] := by
  rw [timelineBefore_succ, he]
  rfl

theorem timelineBefore_succ_tick {x : Execution} {j : Nat} {c : Ctx} {d : Nat} {rd : Bool} (he : x.event j = some (.tick c d rd)) :
    x.timelineBefore (j + 1) = x.timelineBefore j ++ [(c, d)] := by
  rw [timelineBefore_succ, he]
  rfl

theorem timelineBefore_succ_spec {x : Execution} {j : Nat} {c : Ctx} {pc n cell w ds : Nat}
    {sc : List TChoice} (he : x.event j = some (.spec c pc n cell w sc ds)) :
    x.timelineBefore (j + 1) = x.timelineBefore j ++ [(c, ds)] := by
  rw [timelineBefore_succ, he]
  rfl

/-- A step that is not a step of timing reads as an event that leaves every timing cell and the timeline. -/
theorem readStep_untimed {s : State} {evs : List Ev} {r : Step} (h : r.isTime = false) :
    (readStep s evs r).setsCell = none ∧ (readStep s evs r).tickOf = none := by
  cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

end Gabbro.Core.AB
