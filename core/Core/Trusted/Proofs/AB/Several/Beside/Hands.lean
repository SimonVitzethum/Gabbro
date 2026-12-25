module

public import Core.Trusted.Proofs.AB.Several.Beside.Even
public import Core.Trusted.Proofs.AB.Read.Held

/-
  The handles the contexts of the program hold beside an execution of B, in the order a `pick` reads them (`Hands`): A
  holds the list B folds over its events.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {n : Nat} {s : State} {st : Step} {e : Ev} {outside : Ctx → Bool}

/-- The contexts of the program before event `n`: context `0` and those started, as `Execution.heldList` counts them. -/
def Execution.own (x : Execution) : Nat → List Ctx
  | 0 => [0]
  | n + 1 => (x.event n).elim (x.own n) (ownStep (x.own n))

/-- One event more, in the list of handles of a context. -/
theorem heldList_next (c : Ctx) (he : x.event n = some e) :
    x.heldList c (n + 1) = heldStep c (x.own n) (x.heldList c n) e := by
  have h1 : ∀ n, (((List.range n).filterMap x.event).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e))
      ([0], [])).1 = x.own n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.foldl_append, Execution.own]
      cases h : x.event n with
      | none => rw [List.filterMap_cons_none h]; exact ih
      | some e => rw [List.filterMap_cons_some h]; exact congrArg (ownStep · e) ih
  unfold Execution.heldList
  rw [List.range_succ, List.filterMap_append, List.foldl_append, List.filterMap_cons_some he]
  exact congrArg (heldStep c · _ e) (h1 n)

/-- The contexts of the program hold in A what they hold in B, in the same order. -/
structure Hands (outside : Ctx → Bool) (x : Execution) (n : Nat) (s : State) : Prop where
  own : ∀ c, c ∈ x.own n ↔ s.started c = true
  held : ∀ c, outside c = false → x.heldList c n = (s.held c).map toHandle

theorem Hands.start (outside : Ctx → Bool) (x : Execution) (dom : Ctx → Domain) :
    Hands outside x 0 (State.empty dom none) :=
  ⟨fun c => by
    show c ∈ [0] ↔ decide (c = 0) = true
    rw [List.mem_singleton, decide_eq_true_iff], fun _ _ => rfl⟩

/-- An event without a step changes no handle. -/
theorem Hands.idle (H : Hands outside x n s) (he : x.event n = some e) (hi : e.idle = true) :
    Hands outside x (n + 1) s := by
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · rw [Execution.own, he]
    refine Iff.trans (Iff.of_eq ?_) (H.own c)
    cases e <;> first | rfl | cases hi
  · rw [heldList_next c he]
    refine Eq.trans ?_ (H.held c hc)
    cases e <;> first | rfl | cases hi

/-- A crash takes every handle. -/
theorem Hands.crash (outside : Ctx → Bool) (he : x.event n = some .crash) :
    Hands outside x (n + 1) (Step.apply s .crash) := by
  refine ⟨fun c => ?_, fun c _ => ?_⟩
  · rw [Execution.own, he]
    show c ∈ [0] ↔ decide (c = 0) = true
    rw [List.mem_singleton, decide_eq_true_iff]
  · rw [heldList_next c he]
    rfl

theorem Hands.pace (H : Hands outside x n s) (h : st.Paces) : Hands outside x n (st.apply s) := by
  cases st <;> first | exact h.elim | exact ⟨H.own, H.held⟩

/-- The step shares a handle the event grants away: what A makes of a grant of an outside party. -/
def Lending (st : Step) (e : Ev) : Prop :=
  ∃ c d cap a shp, st = .share c d cap shp ∧ e = .grant c d (toHandle cap) a shp

/-- A step that does what the next event does changes the handles alike. -/
theorem Hands.does (H : Hands outside x n s) (he : x.event n = some e) (h : Does st e)
    (hf : StepFits s st e) (hl : Lending st e → outside e.ctx = true) : Hands outside x (n + 1) (st.apply s) := by
  have hr : ∀ snap : Snap, st ≠ .restore snap := by rintro snap rfl; cases h
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · rw [Execution.own, he]
    refine Iff.trans (Iff.of_eq ?_) (ownStep_read s [] st hr H.own c)
    cases h <;> rfl
  · rw [heldList_next c he, H.held c hc, ← heldStep_read c s [] st hr H.own]
    cases h with
    | alloc =>
      cases (show _ = _ from hf.1)
      rfl
    | @lend c₀ d shp cap a =>
      have hne : c₀ ≠ c := fun h => by
        have h1 : outside c₀ = true := hl ⟨_, _, _, _, _, rfl, rfl⟩
        rw [h, hc] at h1
        cases h1
      show (if d = c then _ else if c₀ = c then _ else _) = if d = c then _ else _
      rw [if_neg hne]
    | _ => rfl

end Gabbro.Core.Axiomatic
