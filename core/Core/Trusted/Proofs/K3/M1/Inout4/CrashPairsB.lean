module

public import Core.Trusted.Proofs.K3.M1.Inout4.FormsB
public import Core.Trusted.Proofs.K3.PG.FormsB
public import Core.Trusted.Proofs.K3.B.PortableB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Crash pairs and the runtime exclusions at the ask-once family over B (assignment
  K3-W2b r4): classified events are no allocation, access, lock or join, a context
  other than `0` does nothing but crash in an execution from them, and their crash
  pairs are pairwise in happens-before.
-/

/-- A classified event of the family is no allocation. -/
theorem bformInout_not_alloc {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c b s g o l : Nat} {kk : CellKind} {p du shp : Nat} {ly : Nat → Option (Nat × Nat)}
    (heq : e = .alloc c b s g o l kk p du ly shp) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is no lock wait. -/
theorem bformInout_not_lockWait {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c l : Nat} (heq : e = .lockWait c l) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l0, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is no lock acquire. -/
theorem bformInout_not_lockAcquire {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c l r : Nat} (heq : e = .lockAcquire c l r) : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l0, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is no join. -/
theorem bformInout_not_join {base : Nat} {e : Ev} (h : BEventFormInout base e)
    {c c' : Nat} (heq : e = .join c c') : False := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> cases heq

/-- A classified event of the family is an event of context `0`. -/
theorem ctx0_of_bformInout {base : Nat} {e : Ev} (h : BEventFormInout base e) :
    e.ctx = 0 := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> rfl

/-- The crash pairs of a list of classified events of the family are pairwise in
    happens-before. -/
theorem crashPairs_pairwise_inout {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {base : Nat} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, BEventFormInout base e) →
      (crashPairs pre.length evs).Pairwise
        (fun p q => Hb (Execution.ofList (pre ++ evs) dom dur) p.1 q.1) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _
    exact List.Pairwise.nil
  | cons e evs ih =>
    intro hforms
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      rw [hfilter]
      apply List.Pairwise.cons
      · intro p hp
        obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
        obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
        have hcrashP : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
        rw [hcrashP] at hk
        have hevHead : (pre ++ .crash :: evs)[pre.length]? = some .crash := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
        have hevP : (pre ++ .crash :: evs)[p.1]? = some .crash := by
          rw [hik, List.getElem?_append_right (by omega)]
          have hsub : pre.length + 1 + k - pre.length = k + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hk
        exact hb_crash_left_pg (by omega) hevHead ⟨.crash, hevP⟩
      · exact ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l', rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
        · rfl
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) =
          crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      rw [hfilter]
      exact ih'

/-- The crash events of an execution from classified events of the family are the
    events of any other context. -/
theorem eventsOf_ne_inout {base : Nat} {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {c : Ctx} (hc : c ≠ 0)
    (hforms : ∀ e ∈ evs, BEventFormInout base e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · have hctx0 := ctx0_of_bformInout hform
      exact (hc (hctx0.symm.trans hctx).symm).elim
    · subst hcrash
      exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
  · intro p hp
    obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
    have hcrash : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
    refine ⟨?_, Or.inr hcrash⟩
    show (Execution.ofList evs dom dur).event p.1 = some p.2
    rw [hik]
    simp only [Nat.zero_add, ofList_event]
    exact hk
  · exact crashPairs_pairwise_inout (pre := ([] : List Ev)) (evs := evs) hforms

/-- A context other than `0` does nothing but crash in an execution from classified
    events of the family. -/
theorem thread_crashPairs_inout {code : Code} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {hw : Hw} {base : Nat} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, BEventFormInout base e) →
      ∀ (t : TCtl) (c : Ctx),
      Thread (Execution.ofList (pre ++ evs) dom dur) code hw c t
        (crashPairs pre.length evs) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _ t _
    exact Thread.done t
  | cons e evs ih =>
    intro hforms t c
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) (TCtl.init code c) c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      show Thread (Execution.ofList (pre ++ .crash :: evs) dom dur) code hw c t
        (crashPairs pre.length (.crash :: evs))
      rw [hfilter]
      exact Thread.crash ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l', rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
        · rfl
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) t c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) =
          crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      show Thread (Execution.ofList (pre ++ e :: evs) dom dur) code hw c t
        (crashPairs pre.length (e :: evs))
      rw [hfilter]
      exact ih'


end Gabbro.Core.Goal.M1.Inout
