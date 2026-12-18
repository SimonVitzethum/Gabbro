module

public import Core.Trusted.Proofs.K3.B.PortableBThread

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread reading with crash markers for the SC leg at `p0` (assignment K3-SC): an event
  survives for context `c` when it is no timing event and either a crash or a non-hardware
  event of `c`. For a well-formed execution and for an execution built from a list, the
  `ThreadIsC` list is exactly the surviving events, untimed and in index order; for `p0` the
  surviving events of an execution are those of the thread of context `0`.
-/

/-- Whether an event belongs to the thread of `c` with crashes, as a Boolean. -/
def scSurvBool (c : Ctx) : Ev → Bool
  | .crash => true
  | e => !e.timing && ((e.ctx == c) && !e.ofHw)

/-- The Boolean thread test reads as the membership condition of `ThreadIsC`. -/
theorem scSurvBool_eq_true_iff {c : Ctx} {e : Ev} :
    scSurvBool c e = true ↔ e.timing = false ∧ (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  cases e <;> simp only [scSurvBool, Ev.timing, Ev.ctx, Ev.ofHw, Bool.and_eq_true,
    Bool.not_eq_true, Bool.not_false, Bool.not_true, beq_iff_eq, false_or, or_false,
    reduceCtorEq, eq_self_iff_true, true_and, and_true, true_or, false_and, and_false]

/-- The surviving event of context `c` from one event, untimed, if it survives. -/
def scSurvEv (c : Ctx) (e : Ev) : Option Ev :=
  if scSurvBool c e then some e.untimed else none

/-- The surviving-event map is present exactly at the events of `ThreadIsC`. -/
theorem scSurvEv_isSome {c : Ctx} {e : Ev} :
    (scSurvEv c e).isSome = true ↔
      e.timing = false ∧ (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  cases hb : scSurvBool c e with
  | false =>
    constructor
    · intro h
      simp only [scSurvEv, hb, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
    · intro hcond
      have hbtrue : scSurvBool c e = true := scSurvBool_eq_true_iff.mpr hcond
      rw [hb] at hbtrue
      cases hbtrue
  | true =>
    constructor
    · intro _
      exact scSurvBool_eq_true_iff.mp hb
    · intro _
      simp only [scSurvEv, hb, ↓reduceIte, Option.isSome_some]

/-- The surviving-event map at a surviving event is its untimed reading. -/
theorem scSurvEv_of_cond {c : Ctx} {e : Ev}
    (hcond : e.timing = false ∧ (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false))) :
    scSurvEv c e = some e.untimed := by
  have hb : scSurvBool c e = true := scSurvBool_eq_true_iff.mpr hcond
  simp only [scSurvEv, hb, ↓reduceIte]

/-- The surviving-event map is absent away from the `ThreadIsC` condition. -/
theorem scSurvEv_none_of_not {c : Ctx} {e : Ev}
    (h : ¬ (e.timing = false ∧ (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)))) :
    scSurvEv c e = none := by
  have hb : scSurvBool c e = false := by
    cases hb2 : scSurvBool c e with
    | false => rfl
    | true => exact (h (scSurvBool_eq_true_iff.mp hb2)).elim
  simp only [scSurvEv, hb, Bool.false_eq_true, ↓reduceIte]

/-- The surviving events of a list, untimed and in order. -/
def scSurvEvs (evs : List Ev) (c : Ctx) : List Ev :=
  evs.filterMap (scSurvEv c)

/-- The bind of the surviving-event map is present exactly at the `ThreadIsC` events. -/
theorem bind_scSurvEv_isSome {o : Option Ev} {c : Ctx} :
    (o.bind (scSurvEv c)).isSome = true ↔
      ∃ e, o = some e ∧ e.timing = false ∧ (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  cases o with
  | none =>
    constructor
    · intro h
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true] at h
    · rintro ⟨e, he, -⟩
      cases he
  | some e =>
    constructor
    · intro h
      exact ⟨e, rfl, scSurvEv_isSome.mp h⟩
    · rintro ⟨e', he', htim, hdisj⟩
      have hee : e' = e := (Option.some.inj he').symm
      subst hee
      exact scSurvEv_isSome.mpr ⟨htim, hdisj⟩

/-- The surviving indices of an execution for the `ThreadIsC` reading. -/
def scIdxX (x : Execution) (c : Ctx) : List Nat :=
  (List.range x.size).filter (fun i => ((x.event i).bind (scSurvEv c)).isSome)

/-- The surviving events of an execution for the `ThreadIsC` reading, untimed and in order. -/
def scSurvListX (x : Execution) (c : Ctx) : List Ev :=
  (List.range x.size).filterMap (fun i => (x.event i).bind (scSurvEv c))

/-- Membership in the surviving indices of an execution. -/
theorem mem_scIdxX {x : Execution} (hx : x.WellFormed) {c i : Nat} :
    i ∈ scIdxX x c ↔ ∃ e, x.event i = some e ∧ e.timing = false ∧
      (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  constructor
  · intro hi
    obtain ⟨-, hisSome⟩ := List.mem_filter.mp hi
    exact bind_scSurvEv_isSome.mp hisSome
  · rintro ⟨e, he, htim, hdisj⟩
    have hlen : i < x.size := by
      have h1 : (x.event i).isSome = true := by rw [he]; rfl
      exact (hx.domain i).mp h1
    rw [scIdxX, List.mem_filter]
    exact ⟨List.mem_range.mpr hlen, bind_scSurvEv_isSome.mpr ⟨e, he, htim, hdisj⟩⟩

/-- The surviving events are the untimed events at the surviving indices. -/
theorem scSurvListX_eq_map {x : Execution} {c : Ctx} :
    scSurvListX x c = (scIdxX x c).map
      (fun i => ((x.event i).bind (scSurvEv c)).getD .crash) :=
  filterMap_eq_map_filter_getD _ _ _

/-- The `ThreadIsC` list of a well-formed execution is its surviving list. -/
theorem threadIsC_iff_survListCX {x : Execution} (hx : x.WellFormed) {c : Ctx} {es : List Ev} :
    x.ThreadIsC Ev.untimed c es ↔ es = scSurvListX x c := by
  have hsortedIdx : (scIdxX x c).SortedLT :=
    ((List.sortedLT_range x.size).pairwise.filter _).sortedLT
  have hsurvEq : scSurvListX x c = (scIdxX x c).map
      (fun i => ((x.event i).bind (scSurvEv c)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  have hgetD : ∀ i ∈ scIdxX x c, ((x.event i).bind (scSurvEv c)).getD .crash =
      ((x.event i).map Ev.untimed).getD .crash := by
    intro i hi
    obtain ⟨e, he, hcond⟩ := (mem_scIdxX hx).mp hi
    have hbind : (x.event i).bind (scSurvEv c) = some e.untimed := by
      rw [he]
      simp only [Option.bind_some]
      exact scSurvEv_of_cond hcond
    rw [hbind, he]
    simp only [Option.getD_some, Option.map_some]
  constructor
  · rintro ⟨is, hpw, hmem, hmap⟩
    have hsortedIs : is.SortedLT := hpw.sortedLT
    have hidxEq : is = scIdxX x c :=
      List.SortedLT.eq_of_mem_iff hsortedIs hsortedIdx
        (fun i => (hmem i).trans (mem_scIdxX hx).symm)
    have hval : is.map (fun i => ((x.event i).map Ev.untimed).getD .crash) = es := by
      have h2 : is.map (fun i => ((x.event i).map Ev.untimed).getD .crash) =
          (is.map (fun i => (x.event i).map Ev.untimed)).map (fun o => o.getD .crash) := by
        rw [List.map_map]
        rfl
      rw [h2, hmap]
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    rw [hsurvEq, ← hidxEq, ← hval]
    apply List.map_congr_left
    intro i hi
    exact (hgetD i (by rw [← hidxEq]; exact hi)).symm
  · intro hes
    subst hes
    refine ⟨scIdxX x c, hsortedIdx.pairwise, fun i => mem_scIdxX hx, ?_⟩
    rw [hsurvEq, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hbind : ((x.event i).bind (scSurvEv c)).getD .crash =
        ((x.event i).map Ev.untimed).getD .crash := hgetD i hi
    simp only [Function.comp_def]
    rw [hbind]
    obtain ⟨e, he, -⟩ := (mem_scIdxX hx).mp hi
    rw [he]
    simp only [Option.map_some, Option.getD_some]

/-- The surviving indices of a list for the `ThreadIsC` reading. -/
def scIdxList (evs : List Ev) (c : Ctx) : List Nat :=
  (List.range evs.length).filter (fun i => ((evs[i]?).bind (scSurvEv c)).isSome)

/-- Membership in the surviving indices of a list. -/
theorem mem_scIdxList {evs : List Ev} {c i : Nat} :
    i ∈ scIdxList evs c ↔ ∃ e, evs[i]? = some e ∧ e.timing = false ∧
      (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) := by
  constructor
  · intro hi
    obtain ⟨-, hisSome⟩ := List.mem_filter.mp hi
    exact bind_scSurvEv_isSome.mp hisSome
  · rintro ⟨e, he, htim, hdisj⟩
    have hlen : i < evs.length := (List.getElem_of_getElem? he).1
    rw [scIdxList, List.mem_filter]
    exact ⟨List.mem_range.mpr hlen, bind_scSurvEv_isSome.mpr ⟨e, he, htim, hdisj⟩⟩

/-- The surviving events of a list are the untimed events at its surviving indices. -/
theorem scSurvEvs_eq_map {evs : List Ev} {c : Ctx} :
    scSurvEvs evs c =
      (scIdxList evs c).map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) := by
  have h1 : scSurvEvs evs c =
      (scIdxList evs c).map (fun i => ((evs[i]?).bind (scSurvEv c)).getD .crash) := by
    rw [scSurvEvs, filterMap_range_bind, filterMap_eq_map_filter_getD]
    rfl
  rw [h1]
  apply List.map_congr_left
  intro i hi
  obtain ⟨e, he, hcond⟩ := mem_scIdxList.mp hi
  rw [he]
  simp only [scSurvEv_of_cond hcond, Option.bind_some, Option.map_some, Option.getD_some]

/-- The `ThreadIsC` list of an execution built from a list is its surviving list. -/
theorem threadIsC_ofList_iff {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} {es : List Ev} :
    (Execution.ofList evs dom dur).ThreadIsC Ev.untimed c es ↔ es = scSurvEvs evs c := by
  have hsortedIdx : (scIdxList evs c).SortedLT :=
    ((List.sortedLT_range evs.length).pairwise.filter _).sortedLT
  constructor
  · rintro ⟨is, hpw, hmem, hmap⟩
    have hsortedIs : is.SortedLT := hpw.sortedLT
    have hmap' : is.map (fun i => (evs[i]?).map Ev.untimed) = es.map some := hmap
    have hmem' : ∀ i, i ∈ is ↔ ∃ e, evs[i]? = some e ∧ e.timing = false ∧
        (e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) := fun i => hmem i
    have hidxEq : is = scIdxList evs c :=
      List.SortedLT.eq_of_mem_iff hsortedIs hsortedIdx
        (fun i => (hmem' i).trans mem_scIdxList.symm)
    have hval : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) = es := by
      have h2 : is.map (fun i => ((evs[i]?).map Ev.untimed).getD .crash) =
          (is.map (fun i => (evs[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
        rw [List.map_map]
        rfl
      rw [h2, hmap']
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    rw [scSurvEvs_eq_map, ← hidxEq, hval]
  · intro hes
    subst hes
    refine ⟨scIdxList evs c, hsortedIdx.pairwise, fun i => mem_scIdxList, ?_⟩
    rw [scSurvEvs_eq_map, List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨e, he, -⟩ := mem_scIdxList.mp hi
    show (evs[i]?).map Ev.untimed = some (((evs[i]?).map Ev.untimed).getD .crash)
    rw [he]
    simp only [Option.map_some, Option.getD_some]

/-- A surviving event of `p0` in B for a context other than `0` is a crash. -/
theorem crash_of_survBForm {c : Ctx} (hc : c ≠ 0) {e : Ev} (h : BEventForm e)
    (htim : e.timing = false) (hdisj : e = .crash ∨ (e.ctx = c ∧ e.ofHw = false)) :
    e = .crash := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc
  · rfl
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · simp only [Ev.timing, Bool.true_eq_false] at htim
  · rcases hdisj with hh | ⟨hctx, -⟩
    · cases hh
    · exact absurd hctx.symm hc

/-- The surviving events of an execution of `p0` are those of its thread of context `0`. -/
theorem scSurvListX_eq_filterMap {x : Execution} (hx : x.WellFormed)
    (hform : ∀ i e, x.event i = some e → BEventForm e) {evs : List (Nat × Ev)}
    (hev : x.EventsOf 0 evs) (c : Ctx) :
    scSurvListX x c = evs.filterMap (fun p => scSurvEv c p.2) := by
  have hfilterEq : evs.filterMap (fun p => scSurvEv c p.2) =
      (evs.filter (fun p => (scSurvEv c p.2).isSome)).map
        (fun p => (scSurvEv c p.2).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  have hsortedIdx : (scIdxX x c).SortedLT :=
    ((List.sortedLT_range x.size).pairwise.filter _).sortedLT
  have hsortedPairs : ((evs.filter (fun p => (scSurvEv c p.2).isSome)).map
      Prod.fst).SortedLT := by
    have hpw : (evs.filter (fun p => (scSurvEv c p.2).isSome)).Pairwise
        (fun p q => p.1 < q.1) :=
      (hev.2.2.filter _).imp (fun {p q} hpq => hx.hbForward p.1 q.1 hpq)
    exact (hpw.map Prod.fst (fun {p q} hpq => hpq)).sortedLT
  have hidxEq : scIdxX x c =
      (evs.filter (fun p => (scSurvEv c p.2).isSome)).map Prod.fst := by
    apply List.SortedLT.eq_of_mem_iff hsortedIdx hsortedPairs
    · intro i
      constructor
      · intro hi
        obtain ⟨e, he, htim, hdisj⟩ := (mem_scIdxX hx).mp hi
        have hmem : (i, e) ∈ evs := by
          by_cases hcrash : e = .crash
          · exact hev.1 i e he (Or.inr hcrash)
          · have hctx : e.ctx = c ∧ e.ofHw = false := by
              rcases hdisj with hh | hh
              · exact absurd hh hcrash
              · exact hh
            by_cases hc0 : c = 0
            · subst hc0
              exact hev.1 i e he (Or.inl ⟨hctx.1, hctx.2⟩)
            · have hcrashE := crash_of_survBForm hc0 (hform i e he) htim hdisj
              exact hev.1 i e he (Or.inr hcrashE)
        have hsurv : (scSurvEv c e).isSome = true :=
          scSurvEv_isSome.mpr ⟨htim, hdisj⟩
        exact List.mem_map.mpr ⟨(i, e), List.mem_filter.mpr ⟨hmem, hsurv⟩, rfl⟩
      · intro hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hpEv, hpSurv⟩ := List.mem_filter.mp hp
        obtain ⟨hevEq, -⟩ := hev.2.1 p hpEv
        obtain ⟨htim, hdisj⟩ := scSurvEv_isSome.mp hpSurv
        exact (mem_scIdxX hx).mpr ⟨p.2, hevEq, htim, hdisj⟩
  have hsurvEq : scSurvListX x c = (scIdxX x c).map
      (fun i => ((x.event i).bind (scSurvEv c)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  rw [hsurvEq, hfilterEq, hidxEq, List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hevEq, -⟩ := hev.2.1 p (List.mem_filter.mp hp).1
  obtain ⟨htim, hdisj⟩ := scSurvEv_isSome.mp (List.mem_filter.mp hp).2
  simp only [Function.comp_def]
  rw [hevEq]
  simp only [Option.bind_some, scSurvEv_of_cond ⟨htim, hdisj⟩, Option.getD_some]

end Gabbro.Core.Goal
