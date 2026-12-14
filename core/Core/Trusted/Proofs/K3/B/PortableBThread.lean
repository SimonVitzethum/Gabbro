module

public import Core.Trusted.Proofs.K3.B.PortableBForms
public import Core.Trusted.Proofs.K3.A.PortableA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The untimed threads of an execution, read off its event indices (assignment K3-B5): for a
  well-formed execution the thread list of context `c` is the surviving events in index order,
  for an execution from a list it is the surviving events of the list, and for context `0` of
  `p0` both readings agree with the filtered thread derivation.
-/

/-- The surviving events of an execution for context `c`, untimed and in index order. -/
def survListX (x : Execution) (c : Ctx) : List Ev :=
  (List.range x.size).filterMap (fun i => (x.event i).bind (threadSurvEv c))

/-- The bind of the surviving-event map at an index is present exactly at the surviving events
    of that index. -/
theorem bind_threadSurvEv_isSome {x : Execution} {c i : Nat} :
    ((x.event i).bind (threadSurvEv c)).isSome = true ↔
      ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  cases he : x.event i with
  | none =>
    constructor
    · intro h
      simp only [he, Option.bind_none, Option.isSome_none] at h
      cases h
    · rintro ⟨e, he', -⟩
      rw [he] at he'
      cases he'
  | some e =>
    constructor
    · intro h
      by_cases hcond : e.ctx = c ∧ e.ofHw = false ∧ e.timing = false
      · exact ⟨e, rfl, hcond.1, hcond.2.1, hcond.2.2⟩
      · have hnone : threadSurvEv c e = none := by
          simp only [threadSurvEv, hcond, ↓reduceIte, ite_false]
        simp only [he, Option.bind_some, hnone, Option.isSome_none] at h
        cases h
    · rintro ⟨e', he', hctx, hofw, htim⟩
      have hee : e' = e := Option.some.inj (he'.symm.trans he)
      subst hee
      simp only [threadSurvEv, hctx, hofw, htim, eq_self_iff_true, true_and, and_true,
        ↓reduceIte, Option.bind_some, Option.isSome_some]

/-- The surviving indices of an execution are those below its size whose event survives. -/
theorem mem_survIdx {x : Execution} (hx : x.WellFormed) {c i : Nat} :
    i ∈ (List.range x.size).filter (fun i => ((x.event i).bind (threadSurvEv c)).isSome) ↔
      ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  constructor
  · intro hi
    obtain ⟨-, hisSome⟩ := List.mem_filter.mp hi
    exact bind_threadSurvEv_isSome.mp hisSome
  · rintro ⟨e, he, hctx, hofw, htim⟩
    have hlen : i < x.size := by
      have h1 : (x.event i).isSome = true := by rw [he]; rfl
      exact (hx.domain i).mp h1
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hlen, bind_threadSurvEv_isSome.mpr ⟨e, he, hctx, hofw, htim⟩⟩

/-- The thread of a well-formed execution, read untimed, is its surviving events in index
    order: program order on one context is the index order. -/
theorem threadIs_iff_survList {x : Execution} (hx : x.WellFormed) {c : Ctx} {es : List Ev} :
    x.ThreadIs Ev.untimed c es ↔ es = survListX x c := by
  have hsortedIdx : ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome)).SortedLT :=
    ((List.sortedLT_range x.size).pairwise.filter _).sortedLT
  have hsurvEq : survListX x c = ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome)).map
        (fun i => ((x.event i).bind (threadSurvEv c)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  have hgetD : ∀ i ∈ (List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome),
      ((x.event i).bind (threadSurvEv c)).getD .crash =
        ((x.event i).map Ev.untimed).getD .crash := by
    intro i hi
    obtain ⟨e, he, hctx, hofw, htim⟩ := (mem_survIdx hx).mp hi
    have hbind : (x.event i).bind (threadSurvEv c) = some (Ev.untimed e) := by
      rw [he]
      simp only [threadSurvEv, hctx, hofw, htim, eq_self_iff_true, true_and, and_true,
        ↓reduceIte, Option.bind_some]
    rw [hbind, he]
    simp only [Option.getD_some, Option.map_some]
  constructor
  · rintro ⟨is, hpw, hmem, hmap⟩
    have hsortedIs : is.SortedLT :=
      (hpw.imp (fun hij => hx.hbForward _ _ (Hb.po hij))).sortedLT
    have hmap' : is.map (fun i => (x.event i).map Ev.untimed) = es.map some := hmap
    have hidxEq : is = (List.range x.size).filter
        (fun i => ((x.event i).bind (threadSurvEv c)).isSome) :=
      List.SortedLT.eq_of_mem_iff hsortedIs hsortedIdx
        (fun i => (hmem i).trans (mem_survIdx hx).symm)
    have hval : is.map (fun i => ((x.event i).map Ev.untimed).getD .crash) = es := by
      have h2 : is.map (fun i => ((x.event i).map Ev.untimed).getD .crash) =
          (is.map (fun i => (x.event i).map Ev.untimed)).map (fun o => o.getD .crash) := by
        rw [List.map_map]
        rfl
      rw [h2, hmap']
      simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
    rw [hsurvEq, ← hidxEq, hval]
    apply List.map_congr_left
    intro i hi
    exact (hgetD i ((hidxEq ▸ hi))).symm
  · intro hes
    subst hes
    refine ⟨(List.range x.size).filter (fun i => ((x.event i).bind (threadSurvEv c)).isSome),
      ?_, fun i => mem_survIdx hx, ?_⟩
    · apply List.Pairwise.imp_of_mem _ hsortedIdx.pairwise
      intro a b ha hb hab
      obtain ⟨ea, hea, hctxa, hofHwa, htimA⟩ := (mem_survIdx hx).mp ha
      obtain ⟨eb, heb, hctxb, hofHwb, -⟩ := (mem_survIdx hx).mp hb
      have hne : a ≠ b := by omega
      have htot := hx.poTotal a b ea eb hne hea heb (by rw [hctxa, hctxb]) hofHwa hofHwb
      rcases htot with hpo | hpo
      · exact hpo
      · have hlt : b < a := hx.hbForward b a (Hb.po hpo)
        omega
    · rw [hsurvEq, List.map_map]
      apply List.map_congr_left
      intro i hi
      have hbind : ((x.event i).bind (threadSurvEv c)).getD .crash =
          ((x.event i).map Ev.untimed).getD .crash := hgetD i hi
      rw [hbind]
      obtain ⟨e, he, -, -, -⟩ := (mem_survIdx hx).mp hi
      rw [he]
      simp only [Option.map_some, Option.getD_some]

/-- The surviving events of a well-formed execution for context `0` are those of its thread
    events, which list exactly the surviving indices in happens-before order. -/
theorem survListX_eq_filterMap {x : Execution} (hx : x.WellFormed) {evs : List (Nat × Ev)}
    (hev : x.EventsOf 0 evs) :
    survListX x 0 = evs.filterMap (fun p => threadSurvEv 0 p.2) := by
  have hfilterEq : evs.filterMap (fun p => threadSurvEv 0 p.2) =
      (evs.filter (fun p => (threadSurvEv 0 p.2).isSome)).map
        (fun p => (threadSurvEv 0 p.2).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  have hsurvEq : survListX x 0 = ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv 0)).isSome)).map
        (fun i => ((x.event i).bind (threadSurvEv 0)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  have hsortedIdx : ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv 0)).isSome)).SortedLT :=
    ((List.sortedLT_range x.size).pairwise.filter _).sortedLT
  have hsortedPairs : (evs.filter (fun p => (threadSurvEv 0 p.2).isSome)).SortedLT := by
    have hpw : (evs.filter (fun p => (threadSurvEv 0 p.2).isSome)).Pairwise
        (fun p q => Hb x p.1 q.1) :=
      (hev.2.2.filter _).imp (fun {p q} hpq => hpq)
    exact (hpw.imp (fun {p q} hpq => hx.hbForward p.1 q.1 hpq)).sortedLT
  have hidxEq : ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv 0)).isSome)) =
      (evs.filter (fun p => (threadSurvEv 0 p.2).isSome)).map Prod.fst := by
    apply List.SortedLT.eq_of_mem_iff hsortedIdx
    · exact (hsortedPairs.map Prod.fst).sortedLT
    · intro i
      constructor
      · intro hi
        obtain ⟨e, he, hctx, hofw, htim⟩ := (mem_survIdx hx).mp hi
        have hmem : (i, e) ∈ evs := hev.1 i e he (Or.inl ⟨hctx, hofw⟩)
        have hsurv : (threadSurvEv 0 e).isSome = true := by
          simp only [threadSurvEv, hctx, hofw, htim, eq_self_iff_true, true_and, and_true,
            ↓reduceIte, Option.isSome_some]
        exact List.mem_map.mpr ⟨(i, e), List.mem_filter.mpr ⟨hmem, hsurv⟩, rfl⟩
      · intro hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hpEv, hpSurv⟩ := List.mem_filter.mp hp
        obtain ⟨hevEq, hdisj⟩ := hev.2.1 p hpEv
        apply (mem_survIdx hx).mpr
        refine ⟨p.2, hevEq, ?_, ?_, ?_⟩
        · by_cases hcond : p.2.ctx = 0 ∧ p.2.ofHw = false ∧ p.2.timing = false
          · exact hcond.1
          · have hnone : threadSurvEv 0 p.2 = none := by
              simp only [threadSurvEv, hcond, ↓reduceIte, ite_false]
            simp only [hnone, Option.isSome_none] at hpSurv
            cases hpSurv
        · by_cases hcond : p.2.ctx = 0 ∧ p.2.ofHw = false ∧ p.2.timing = false
          · exact hcond.2.1
          · have hnone : threadSurvEv 0 p.2 = none := by
              simp only [threadSurvEv, hcond, ↓reduceIte, ite_false]
            simp only [hnone, Option.isSome_none] at hpSurv
            cases hpSurv
        · by_cases hcond : p.2.ctx = 0 ∧ p.2.ofHw = false ∧ p.2.timing = false
          · exact hcond.2.2
          · have hnone : threadSurvEv 0 p.2 = none := by
              simp only [threadSurvEv, hcond, ↓reduceIte, ite_false]
            simp only [hnone, Option.isSome_none] at hpSurv
            cases hpSurv
  rw [hsurvEq, hfilterEq, hidxEq, List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hevEq, -⟩ := hev.2.1 p (List.mem_filter.mp hp).1
  simp only [Function.comp_def]
  rw [hevEq]
  simp only [Option.bind_some]

/-- A survive-map at a context other than `0` is empty on an event of context `0`. -/
theorem threadSurvEv_none_of_ne {c : Ctx} (hc : c ≠ 0) {e : Ev} (hctx : e.ctx = 0)
    (hof : e.ofHw = true ∨ e.ctx ≠ c) : threadSurvEv c e = none := by
  simp only [threadSurvEv]
  by_cases hcond : e.ctx = c ∧ e.ofHw = false ∧ e.timing = false
  · rcases hof with hof | hof
    · rw [hof] at hcond
      simp only [Bool.true_eq_false, and_false, ↓reduceIte, ite_false] at hcond
    · exact absurd hcond.1 hof
  · simp only [hcond, ↓reduceIte, ite_false]

/-- No event of `p0` in B survives for a context other than `0`. -/
theorem threadSurvEv_none_of_bform {c : Ctx} (hc : c ≠ 0) {e : Ev} (h : BEventForm e) :
    threadSurvEv c e = none := by
  have hne0 : ¬ ((0 : Nat) = c) := fun hh => hc hh.symm
  rcases h with rfl | ⟨d, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
    simp only [threadSurvEv, sendEvN, Ev.ctx, Ev.ofHw, Ev.timing, hne0, Bool.true_eq_false,
      and_false, false_and, ↓reduceIte, ite_false]

/-- The surviving list of `p0` in B for a context other than `0` is empty. -/
theorem survListX_ne_zero {x : Execution} (hx : x.WellFormed) {h : Hw}
    (hform : ∀ i e, x.event i = some e → BEventForm e) {c : Ctx} (hc : c ≠ 0) :
    survListX x c = [] := by
  have hfilterNil : ∀ i ∈ List.range x.size,
      ¬ (((x.event i).bind (threadSurvEv c)).isSome = true) := by
    intro i hi hisSome
    have hlen : i < x.size := List.mem_range.mp hi
    have hsome : (x.event i).isSome = true := (hx.domain i).mpr hlen
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hnone : threadSurvEv c e = none := threadSurvEv_none_of_bform hc (hform i e he)
    simp only [he, Option.bind_some, hnone, Option.isSome_none] at hisSome
    cases hisSome
  have hEq : survListX x c = ((List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome)).map
        (fun i => ((x.event i).bind (threadSurvEv c)).getD .crash) :=
    filterMap_eq_map_filter_getD _ _ _
  rw [hEq]
  have hnil : (List.range x.size).filter
      (fun i => ((x.event i).bind (threadSurvEv c)).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    exact hfilterNil
  rw [hnil]
  rfl

/-- No built event survives for a context other than `0`. -/
theorem threadSurvEv_none_of_yform {c : Ctx} (hc : c ≠ 0) {e : Ev} (h : YEvForm e) :
    threadSurvEv c e = none := by
  have hne0 : ¬ ((0 : Nat) = c) := fun hh => hc hh.symm
  rcases h with rfl | ⟨d, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl <;>
    simp only [threadSurvEv, sendEvN, Ev.ctx, Ev.ofHw, Ev.timing, hne0, Bool.true_eq_false,
      and_false, false_and, ↓reduceIte, ite_false]

/-- The surviving list of a built execution for a context other than `0` is empty. -/
theorem threadSurvEvs_ne_zero {c : Ctx} (hc : c ≠ 0) :
    ∀ {l : List Ev}, (∀ e ∈ l, YEvForm e) → threadSurvEvs l c = [] := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons e l ih =>
    intro hforms
    simp only [threadSurvEvs, List.filterMap_cons,
      threadSurvEv_none_of_yform hc (hforms e List.mem_cons_self), Option.toList_none,
      List.nil_append]
    exact ih (fun e' he' => hforms e' (List.mem_cons_of_mem _ he'))

end Gabbro.Core.Goal
