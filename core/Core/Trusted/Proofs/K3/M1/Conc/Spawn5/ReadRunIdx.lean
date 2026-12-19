module

public import Core.Trusted.Reading
public import Core.Trusted.Ref.Reach

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Indices in the reading of an A run (`readRun`): the reading appends one event per
  step, so the prefix already read is kept verbatim, the first new step lands right
  after it, and a spawn, join or forced-exit step at position `k` of the emitted run
  is read at position `evs.length + k` (the spawn and join readings do not depend on
  the state or the events read so far; the forced-exit reading exists at that index
  with the held list of the state before it). With the conversions between `Reaches`
  and `ReachesBy`, an A occurrence reaches a B execution at the same step kind.
-/

/-- The events already read stay at the front of the reading of a run. -/
theorem readRun_prefix {s : State} {evs : List Ev} {rs' : List Step} :
    ∀ k, k < evs.length → (AB.readRun s evs rs')[k]? = evs[k]? := by
  induction rs' generalizing s evs with
  | nil =>
    intro k _
    rfl
  | cons r0 rs ih =>
    intro k hk
    have hlt : k < (evs ++ [AB.readStep s evs r0]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hpre := ih (s := r0.apply s) (evs := evs ++ [AB.readStep s evs r0]) k hlt
    rwa [List.getElem?_append_left hk] at hpre

/-- The first step of a run is read right after the events already read. -/
theorem readRun_first {s : State} {evs : List Ev} {r0 : Step} {rs : List Step} :
    (AB.readRun s evs (r0 :: rs))[evs.length]? = some (AB.readStep s evs r0) := by
  have hlt : evs.length < (evs ++ [AB.readStep s evs r0]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hpre := readRun_prefix (s := r0.apply s) (evs := evs ++ [AB.readStep s evs r0])
    (rs' := rs) evs.length hlt
  rw [List.getElem?_append_right (Nat.le_refl _)] at hpre
  simp only [Nat.sub_self, List.getElem?_cons_zero] at hpre
  exact hpre

/-- A spawn step at position `k` of a run is read as the spawn event at that index. -/
theorem readRun_get_spawn {s : State} {evs : List Ev} {rs : List Step} {k c c' d : Nat}
    (hk : rs[k]? = some (.spawn c c' d)) :
    (AB.readRun s evs rs)[evs.length + k]? = some (.spawn c c' d) := by
  induction rs generalizing s evs k with
  | nil =>
    simp only [List.getElem?_nil, reduceCtorEq] at hk
  | cons r0 rs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have hfirst := readRun_first (s := s) (evs := evs) (r0 := Step.spawn c c' d) (rs := rs)
      simp only [Nat.add_zero, AB.readStep] at hfirst ⊢
      exact hfirst
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have hih := ih (s := r0.apply s) (evs := evs ++ [AB.readStep s evs r0]) hk
      have hidx : evs.length + (k + 1) = (evs ++ [AB.readStep s evs r0]).length + k := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hidx]
      exact hih

/-- A join step at position `k` of a run is read as the join event at that index. -/
theorem readRun_get_join {s : State} {evs : List Ev} {rs : List Step} {k c c' : Nat}
    (hk : rs[k]? = some (.join c c')) :
    (AB.readRun s evs rs)[evs.length + k]? = some (.join c c') := by
  induction rs generalizing s evs k with
  | nil =>
    simp only [List.getElem?_nil, reduceCtorEq] at hk
  | cons r0 rs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have hfirst := readRun_first (s := s) (evs := evs) (r0 := Step.join c c') (rs := rs)
      simp only [Nat.add_zero, AB.readStep] at hfirst ⊢
      exact hfirst
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have hih := ih (s := r0.apply s) (evs := evs ++ [AB.readStep s evs r0]) hk
      have hidx : evs.length + (k + 1) = (evs ++ [AB.readStep s evs r0]).length + k := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hidx]
      exact hih

/-- A forced-exit step at position `k` of a run is read as a forced-exit event at
    that index, with some held list. -/
theorem readRun_get_preempt {s : State} {evs : List Ev} {rs : List Step} {k c c' : Nat}
    (hk : rs[k]? = some (.preempt c c' shp)) :
    ∃ hs shp, (AB.readRun s evs rs)[evs.length + k]? = some (.preempt c c' hs shp) := by
  induction rs generalizing s evs k with
  | nil =>
    simp only [List.getElem?_nil, reduceCtorEq] at hk
  | cons r0 rs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have hfirst := readRun_first (s := s) (evs := evs) (r0 := Step.preempt c c' shp) (rs := rs)
      refine ⟨(s.held c').map AB.toHandle, shp, ?_⟩
      simp only [Nat.add_zero, AB.readStep] at hfirst ⊢
      exact hfirst
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨hs, shp, hih⟩ := ih (s := r0.apply s) (evs := evs ++ [AB.readStep s evs r0]) hk
      have hidx : evs.length + (k + 1) = (evs ++ [AB.readStep s evs r0]).length + k := by
        simp only [List.length_append, List.length_singleton]
        omega
      exact ⟨hs, shp, by rw [hidx]; exact hih⟩

/-- Append of two `ReachesBy` runs. -/
theorem reachesBy_append {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {s t u : Sys} {es1 es2 : List (Option Ev)}
    (h1 : ReachesBy step s es1 t) (h2 : ReachesBy step t es2 u) :
    ReachesBy step s (es1 ++ es2) u := by
  induction h1 with
  | refl s => exact h2
  | cons e hstep _ ih => exact ReachesBy.cons e hstep (ih h2)

/-- Every `Reaches` run is a `ReachesBy` run with its labels. -/
theorem reachesBy_of_reaches {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {s t : Sys} (h : Reaches step s t) : ∃ es, ReachesBy step s es t := by
  induction h with
  | refl s => exact ⟨[], ReachesBy.refl s⟩
  | cons e hstep _ ih =>
    obtain ⟨es, hes⟩ := ih
    exact ⟨e :: es, ReachesBy.cons e hstep hes⟩

end Gabbro.Core.Goal.M1
