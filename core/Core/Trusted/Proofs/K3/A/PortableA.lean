module

public import Core.Trusted.Proofs.K3.A.StepsA
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Induction

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread reading of an event list for portability over A (assignment K3-A5a): an event of
  context `c` survives in `c`'s thread when it is no hardware event and no timing event, read
  untimed. For an execution built from a list (`Execution.ofList`) the surviving thread is
  exactly the `ThreadIs` list: the indices of the thread are forced by their membership and
  their program order, which is their natural order.
-/

/-- The surviving event of context `c` from one event, untimed, if it survives. -/
def threadSurvEv (c : Ctx) (e : Ev) : Option Ev :=
  if e.ctx = c ∧ e.ofHw = false ∧ e.timing = false then some (Ev.untimed e) else none

/-- The surviving events of context `c` in a list, untimed and in order. -/
def threadSurvEvs (evs : List Ev) (c : Ctx) : List Ev :=
  evs.filterMap (threadSurvEv c)

/-- The indices of the surviving events of context `c` in a list. -/
def threadIdx (evs : List Ev) (c : Ctx) : List Nat :=
  (List.range evs.length).filter (fun i => ((evs[i]?).bind (threadSurvEv c)).isSome)

/-- A `filterMap` is a `map` of `getD` over the filter of the successful indices. -/
theorem filterMap_eq_map_filter_getD {α β : Type} (l : List α) (f : α → Option β) (d : β) :
    l.filterMap f = (l.filter (fun i => (f i).isSome)).map (fun i => (f i).getD d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hfa : f a with
    | none =>
      simp only [hfa, List.filterMap_cons, List.filter_cons, Option.isSome_none,
        Option.toList_none, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    | some b =>
      simp only [hfa, List.filterMap_cons, List.filter_cons, Option.isSome_some,
        Option.toList_some, ↓reduceIte, List.map_cons, Option.getD_some, ih]

/-- A `filterMap` over a list is the `filterMap` over its index range. -/
theorem filterMap_range_bind {β : Type} (evs : List Ev) (g : Ev → Option β) :
    evs.filterMap g = (List.range evs.length).filterMap (fun i => (evs[i]?).bind g) := by
  induction evs using List.reverseRecOn with
  | nil => rfl
  | append_singleton evs e ih =>
    have hlast : (evs ++ [e])[evs.length]? = some e := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    have hlen : (evs ++ [e]).length = evs.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.filterMap_append, ih, hlen, List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, List.nil_append, hlast,
      Option.bind_some, List.append_assoc]
    congr 1
    apply List.filterMap_congr
    intro i hi
    rw [List.getElem?_append_left (List.mem_range.mp hi)]

/-- Membership in the surviving indices of a list. -/
theorem mem_threadIdx {evs : List Ev} {c : Ctx} {i : Nat} :
    i ∈ threadIdx evs c ↔
      ∃ e, evs[i]? = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  constructor
  · intro hi
    have hi2 := List.mem_filter.mp hi
    obtain ⟨-, hisSome⟩ := hi2
    cases hgi : evs[i]? with
    | none =>
      rw [hgi] at hisSome
      simp only [Option.bind_none, Option.isSome_none] at hisSome
      cases hisSome
    | some e =>
      rw [hgi] at hisSome
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hisSome
      have hcond : e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
        by_contra hbad
        have hsurv : threadSurvEv c e = none := by
          simp only [threadSurvEv, hbad, ↓reduceIte, ite_false]
        simp only [Option.bind_some] at hx
        rw [hsurv] at hx
        cases hx
      exact ⟨e, rfl, hcond.1, hcond.2.1, hcond.2.2⟩
  · rintro ⟨e, heq, hctx, hofHw, htim⟩
    have hlen : i < evs.length := by
      by_contra hle
      rw [List.getElem?_eq_none_iff.mpr (by omega)] at heq
      cases heq
    rw [threadIdx, List.mem_filter]
    refine ⟨List.mem_range.mpr hlen, ?_⟩
    rw [heq]
    simp only [threadSurvEv, hctx, hofHw, htim, eq_self_iff_true, true_and, and_true, ↓reduceIte,
      Option.bind_some, Option.isSome_some]

/-- The surviving events of a list are the untimed events at its surviving indices. -/
theorem threadSurvEvs_eq_map {evs : List Ev} {c : Ctx} :
    threadSurvEvs evs c =
      (threadIdx evs c).map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) := by
  have h1 : threadSurvEvs evs c =
      (threadIdx evs c).map (fun i => ((evs[i]?).bind (threadSurvEv c)).getD .crash) := by
    rw [threadSurvEvs, filterMap_range_bind, filterMap_eq_map_filter_getD]
    rfl
  rw [h1]
  apply List.map_congr_left
  intro i hi
  obtain ⟨e, heq, hctx, hofHw, htim⟩ := mem_threadIdx.mp hi
  rw [heq]
  simp only [threadSurvEv, hctx, hofHw, htim, eq_self_iff_true, true_and, and_true, ↓reduceIte,
    Option.bind_some, Option.map_some, Option.getD_some]

/-- The thread of an execution from a list, read untimed, is its surviving events. -/
theorem threadIs_ofList_iff {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} {es : List Ev} :
    (Execution.ofList evs dom dur).ThreadIs Ev.untimed c es ↔ es = threadSurvEvs evs c := by
  have hsortedIdx : (threadIdx evs c).SortedLT :=
    ((List.sortedLT_range evs.length).pairwise.filter _).sortedLT
  constructor
  · rintro ⟨is, hpw, hmem, hmap⟩
    have hsortedIs : is.SortedLT := (hpw.imp (fun hij => hij.1)).sortedLT
    have hmap' : is.map (fun i => (evs[i]?).map Ev.untimed) = es.map some := hmap
    have hidxEq : is = threadIdx evs c :=
      List.SortedLT.eq_of_mem_iff hsortedIs hsortedIdx
        (fun i => (hmem i).trans mem_threadIdx.symm)
    have hval : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) = es := by
      have h2 : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) =
          (is.map (fun i => (evs[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
        rw [List.map_map]
        rfl
      rw [h2, hmap']
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    rw [threadSurvEvs_eq_map, ← hidxEq, hval]
  · intro hes
    subst hes
    refine ⟨threadIdx evs c, ?_, fun i => mem_threadIdx, ?_⟩
    · apply List.Pairwise.imp_of_mem _ hsortedIdx.pairwise
      intro a b ha hb hab
      obtain ⟨ea, hea, hctxa, hofHwa, -⟩ := mem_threadIdx.mp ha
      obtain ⟨eb, heb, hctxb, hofHwb, -⟩ := mem_threadIdx.mp hb
      exact ⟨hab, ea, eb, hea, heb, by rw [hctxa, hctxb], hofHwa, hofHwb⟩
    · rw [threadSurvEvs_eq_map, List.map_map]
      apply List.map_congr_left
      intro i hi
      obtain ⟨e, heq, -, -, -⟩ := mem_threadIdx.mp hi
      show (evs[i]?).map Ev.untimed = some (((evs[i]?).map Ev.untimed).getD .crash)
      rw [heq]
      simp only [Option.map_some, Option.getD_some]

end Gabbro.Core.Goal
