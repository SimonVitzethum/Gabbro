module
public import Core.Trusted.Proofs.AB.Sim.FreshFree
/-! Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
    one step constructor per lemma so each proof stays within its heartbeat budget. -/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref Gabbro.Core.Axiomatic
variable {ua : Nat → Nat}
/-- Appended-step case of `freshFree_iff`: access. -/
theorem freshFree_append_access {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc} {c : Ctx} {via : Cap} {ev : Event} {authBy : Option Msg} {dstep : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (hcov : CovInv (readRun (State.empty dom dur) [] run))
    (hdurS : ((State.empty dom dur).after run).durRegion = dur)
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.access c via ev authBy dstep)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.access c via ev authBy dstep)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hevlen' := hevlen
    have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.access c via ev authBy dstep)]) domB dur (ua0 := ua)).Updates
          (readRun (State.empty dom dur) [] run).length l ↔
        ev.kind.writes = true ∧ ev.loc = l := by
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
      constructor
      · intro hU
        rcases hU with (⟨hh, e', a', d', hev', hw', hl'⟩ | ⟨l', w', hh, ee, hev', -, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
        · obtain ⟨-, -, -, -⟩ := Option.some.inj (hevlen'.symm.trans hev')
          exact ⟨hw', hl'⟩
        · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
          exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
          exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · exact absurd (hevlen'.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
      · rintro ⟨hw', hl'⟩
        exact Or.inl (Or.inl ⟨toHandle via, _, _, _, hevlen', hw', hl'⟩)
    by_cases hw : ev.kind.writes = true
    · simp only [Step.apply, hw, ↓reduceIte, List.mem_filter, ih1, readStep, hevlen', reduceCtorEq]
      constructor
      · rintro ⟨hold1, hold2⟩
        refine Or.inl ⟨hold1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_,
          fun _ _ _ _ _ _ _ _ _ _ => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at *)⟩
        · intro _ hwh hU
          rcases decide_eq_true_iff.mp hold2 with h | h
          · exact h (hupd.mp hU).2.symm
          · have h1 := hwh _ _ _ _ rfl
            exact h h1
        · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
          cases heq
      · rintro (⟨holdF, -, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · refine ⟨holdF, ?_⟩
          apply decide_eq_true
          refine Classical.or_iff_not_imp_right.mpr fun hp hloc => ?_
          exact hcl1 (fun l' hl' => by simp only [hevlen', readStep, Option.some.injEq, reduceCtorEq] at hl')
            (fun h' e' a' d' he => by cases he; exact Classical.not_not.mp hp)
            (Or.inl (Or.inl ⟨toHandle via, _, _, _, hevlen', hw, hloc.symm⟩))
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · have hrf : ev.kind.writes = false := by
        cases h : ev.kind.writes with
        | false => rfl
        | true => exact absurd h hw
      simp only [Step.apply, hrf, ↓reduceIte, ih1, readStep, hevlen', reduceCtorEq]
      constructor
      · intro hold
        refine Or.inl ⟨hold, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_,
          fun _ _ _ _ _ _ _ _ _ _ => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at *)⟩
        · intro _ _ hU
          have hw2 := (hupd.mp hU).1
          rw [hrf] at hw2
          cases hw2
        · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
          cases heq
      · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · exact holdF
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
  ·
    simp only [Step.apply, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨w', hh', ee', by omega, ?_, hw3, hl3, ?_, ?_, ?_, ?_, ?_⟩
      · exact hev'
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact h1
        · exact h2
        · intro d
          have := h3 d
          exact this
        · exact h4
      · intro h; cases h
      · intro h; cases h
      · intro d h; cases h
      · intro h' e' v'
        exact Or.inl (fun hh => by cases hh)
    · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h, h4⟩⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
/-- Appended-step case of `freshFree_iff`: devWrite. -/
theorem freshFree_append_devWrite {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {via : Cap} {ev : Event}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
        (hmsr : memorySafeAt ((State.empty dom dur).after run) (.devWrite c via ev))
(herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.devWrite c via ev)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.devWrite c via ev)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
  constructor
  ·
    have hupd : ¬ (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.devWrite c via ev)]) domB dur (ua0 := ua)).Updates
          (readRun (State.empty dom dur) [] run).length l := by
      intro hU
      have hevlen' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.devWrite c via ev)]) domB dur (ua0 := ua)).event
          (readRun (State.empty dom dur) [] run).length =
          some (.devWrite (toHandle via) ev) := hevlen
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults at hU
      simp only [Execution.FreshAt, Execution.ResetsAt] at hU
      rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
        (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
         ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hev'
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hev'
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hev'
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hev'
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hev'
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hev'
      · simp only [hevlen', Option.some.injEq, reduceCtorEq, exists_false, false_and, and_false] at hF
      · simp only [hevlen', Option.some.injEq, reduceCtorEq, exists_false, false_and, and_false] at hR
      · simp only [hevlen', Option.some.injEq, reduceCtorEq] at hfv
    simp only [Step.apply, ih1, readStep, hevlen, reduceCtorEq]
    constructor
    · intro hold
      refine Or.inl ⟨hold, fun h => by simp only [reduceCtorEq] at h, fun h => by simp only [reduceCtorEq] at h, fun _ hU => hupd hU, ?_, ?_⟩
      · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
        simp only [reduceCtorEq] at heq
      · intro l' heq'
        simp only [reduceCtorEq] at heq'
    · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
        d', ly', shp', content', heq, -, -, -⟩)
      · exact holdF
      · simp only [reduceCtorEq] at heq
  ·
    by_cases hl : ev.loc = l
    · have hmsr' : memorySafeAt ((State.empty dom dur).after run) (.devWrite c via ev) := hmsr
      have hwk : ev.kind = .write := hmsr'.1
      simp only [Step.apply, hl, List.find?_cons, decide_eq_true_eq, decide_true, reduceCtorEq, ih2, PendingAt, readStep, hevlen]
      constructor
      · intro _
        exact Or.inr ⟨toHandle via, ev, rfl, by simp only [AccessKind.writes, hwk], hl⟩
      · rintro (⟨-, -, -, -⟩ | ⟨hh, ee, heq, hw3, hl3⟩)
        · intro h
          cases h
        · intro h
          cases h
    · simp only [Step.apply, hl, List.find?_cons, decide_eq_false, decide_false, ih2, PendingAt, readStep, hevlen,
        reduceCtorEq]
      constructor
      · intro h
        obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := h
        refine Or.inl ⟨w', hh', ee', by omega, hev', hw3, hl3, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk1 hk2
          obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 hk2
          exact ⟨h1, h2, h3, h4⟩
        · intro h; cases h
        · intro h; cases h
        · intro d h; cases h
        · intro h' e' v'
          exact Or.inl (fun hh => by cases hh)
      · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, hl3⟩)
        · exact ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3, fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h,
              fun d h => h3 d h, h4⟩⟩⟩
        · obtain ⟨-, rfl⟩ := heq
          exact absurd hl3 hl
/-- Appended-step case of `freshFree_iff`: drainDev. -/
theorem freshFree_append_drainDev {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {l0 : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.drainDev l0)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.drainDev l0)).devPending.find? (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)]) domB dur (ua0 := ua)).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0))
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase, pending_append]
  constructor
  ·
    by_cases hl : l0 = l
    · subst l0
      by_cases hfind : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l) = none
      · simp only [Step.apply, hfind, ih1, readStep, Execution.Updates, Execution.WritesAt,
          Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
        constructor
        · intro hold
          refine Or.inl ⟨ih1.mp hold, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
          · intro hdrain hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', hll, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · have h2 : Ev.drainDev l = Ev.drainDev l' := by
                have h3 := hevlen.symm.trans hev'
                simp only [readStep, Option.some.injEq] at h3
                exact h3
              exact (hdrain l' h2) hll
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
          · intro l' heq' hl' w' hh' ee' hev'' hw' hloc' hwlt
            by_cases hcl : ∃ k, w' < k ∧ k < (readRun (State.empty dom dur) [] run).length ∧
                ((readRun (State.empty dom dur) [] run)[k]? = some (.drainDev l) ∨
                  (readRun (State.empty dom dur) [] run)[k]? = some .crash ∨
                  (∃ d, (readRun (State.empty dom dur) [] run)[k]? = some (.resetDev d)) ∨
                  ∃ h' e' v, (readRun (State.empty dom dur) [] run)[k]? =
                    some (.drainDevTo h' e' v) ∧ h' = hh' ∧ e' = ee' ∧
                    identAlive (fun j => (readRun (State.empty dom dur) [] run)[j]?) l hh' ee' w' (k + 1) = false)
            · exact hcl
            · exfalso
              have hpend : PendingAt (readRun (State.empty dom dur) [] run)
                  (readRun (State.empty dom dur) [] run).length l :=
                ⟨w', hwlt, ⟨hh', ee', hev'', hw', hloc', fun k hk1 hk2 => by
                  have hk3 : ¬ (((readRun (State.empty dom dur) [] run)[k]? = some (.drainDev l)) ∨
                      ((readRun (State.empty dom dur) [] run)[k]? = some .crash) ∨
                      (∃ d, (readRun (State.empty dom dur) [] run)[k]? = some (.resetDev d)) ∨
                      ∃ h' e' v, (readRun (State.empty dom dur) [] run)[k]? =
                        some (.drainDevTo h' e' v) ∧ h' = hh' ∧ e' = ee' ∧
                        identAlive (fun j => (readRun (State.empty dom dur) [] run)[j]?) l hh' ee' w' (k + 1) = false) :=
                    fun h => hcl ⟨k, hk1, hk2, h⟩
                  simp only [not_or] at hk3
                  refine ⟨fun h => hk3.1 h, fun h => hk3.2.1 h, fun d h => hk3.2.2.1 ⟨d, h⟩, ?_⟩
                  intro h' e' v'
                  by_cases hh2 : h' = hh' ∧ e' = ee'
                  · by_cases hb : identAlive (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?) l hh' ee' w' (k + 1) = true
                    · exact Or.inr (Or.inr hb)
                    · have hbf : identAlive (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?) l hh' ee' w' (k + 1) = false := by
                        cases h2 : identAlive (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?) l hh' ee' w' (k + 1) with
                        | false => rfl
                        | true => exact absurd h2 hb
                      exact Or.inl (fun h => hk3.2.2.2 ⟨h', e', v', h, hh2.1, hh2.2, hbf⟩)
                  · exact Or.inr (Or.inl hh2)⟩⟩
              have hfindne := ih2.mpr hpend
              rw [hfind] at hfindne
              exact hfindne rfl
        · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
          · exact ih1.mpr holdF
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      · simp only [Step.apply, hfind, ih1, readStep, Execution.Updates, Execution.WritesAt,
          Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
          Option.isSome_iff_ne_none]
        constructor
        · intro hold
          obtain ⟨pp, hp⟩ := Option.ne_none_iff_exists.mp hfind
          have hold' : l ∈ ((State.empty dom dur).after run).freshFree.filter
              (fun x => decide (x ≠ l)) := by
            rw [← hp] at hold
            exact hold
          obtain ⟨-, hne⟩ := List.mem_filter.mp hold'
          exact ((decide_eq_true_iff.mp hne) rfl).elim
        · rintro (⟨holdF, -, -, -, -, hcl3⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
          · obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp hfind
            obtain ⟨k, hk1, hk2, hk3⟩ := hcl3 l rfl rfl w' hh' ee' hev' hw3 hl3 hw'
            rcases hk3 with (h | h | ⟨d, h⟩ | ⟨h', e', v', h, hh1, he1, hid⟩)
            · exact ((hclearx k hk1 hk2).1 h).elim
            · exact ((hclearx k hk1 hk2).2.1 h).elim
            · exact ((hclearx k hk1 hk2).2.2.1 d h).elim
            · rcases (hclearx k hk1 hk2).2.2.2 h' e' v' with hne | hne | halive
              · exact (hne h).elim
              · exact (hne ⟨hh1, he1⟩).elim
              · rw [hid] at halive
                cases halive
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · by_cases hfind : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.2.loc = l0) = none
      · simp only [Step.apply, hfind, Option.elim, ih1, List.mem_filter, readStep, Execution.Updates, Execution.WritesAt,
          Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
        constructor
        · intro hold
          refine Or.inl ⟨hold, fun h => by simp only [readStep, reduceCtorEq] at h, fun h => by simp only [readStep, reduceCtorEq] at h, ?_, ?_, ?_⟩
          · intro _ hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', hll, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · have hll2 : l0 = l' := by
                have h2 := hevlen.symm.trans hev'
                simp only [readStep, Option.some.injEq, Ev.drainDev.injEq] at h2
                exact h2
              exact hl (hll2.trans hll)
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            cases heq
          · intro l' heq' hl'eq
            have hll' : l' = l0 := by
              injection heq' with h2
              exact h2.symm
            exact absurd (hll'.symm.trans hl'eq) hl
        · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
            d', ly', shp', content', heq, -, -, -⟩)
          · exact holdF
          · cases heq
      · obtain ⟨pp, hp⟩ := Option.ne_none_iff_exists.mp hfind
        simp only [Step.apply, ← hp, Option.elim, ih1, List.mem_filter, readStep, Execution.Updates, Execution.WritesAt,
          Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
        constructor
        · intro hold
          refine Or.inl ⟨hold.1, fun h => by simp only [readStep, reduceCtorEq] at h, fun h => by simp only [readStep, reduceCtorEq] at h, ?_, ?_, ?_⟩
          · intro _ hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', hll, -, -, -, -⟩ | ⟨hh, ee, vv, ww, hev', -⟩ | ⟨l', vv, hev', -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · have hll2 : l0 = l' := by
                have h2 := hevlen.symm.trans hev'
                simp only [readStep, Option.some.injEq, Ev.drainDev.injEq] at h2
                exact h2
              exact hl (hll2.trans hll)
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
              exact absurd (hevlen.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            cases heq
          · intro l' heq' hl'eq
            have hll' : l' = l0 := by
              injection heq' with h2
              exact h2.symm
            exact absurd (hll'.symm.trans hl'eq) hl
        · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
            d', ly', shp', content', heq, -, -, -⟩)
          · refine ⟨holdF, ?_⟩
            exact decide_eq_true (show l ≠ l0 from fun h => hl h.symm)
          · simp only [readStep, reduceCtorEq] at heq
  ·
    by_cases hl : l0 = l
    · subst l0
      simp only [Step.apply, List.find?_eq_none, List.mem_filter, PendingAt, readStep, hevlen, ih2,
        reduceCtorEq]
      constructor
      · intro h
        exact absurd h (by
          intro hh
          apply hh
          simp only [List.find?_eq_none, List.mem_filter, decide_eq_true_eq]
          intro p hp
          exact hp.2)
      · rintro (⟨w', hh', ee', hw', -, -, -, hclearx, hne1, -, -, -⟩ | ⟨hh, ee, heq, -, -⟩)
        · exact absurd rfl hne1
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · have hfind_eq : ∀ xs : List (Nat × Cap × Event),
          (xs.filter (fun p => decide (p.2.2.loc ≠ l0))).find? (fun p => p.2.2.loc = l) ≠ none ↔
          xs.find? (fun p => p.2.2.loc = l) ≠ none := by
        intro xs
        simp only [ne_eq, List.find?_eq_none]
        push_neg
        constructor
        · rintro ⟨x, hx1, hx2⟩
          simp only [List.mem_filter] at hx1
          exact ⟨x, hx1.1, hx2⟩
        · rintro ⟨x, hx1, hx2⟩
          refine ⟨x, List.mem_filter.mpr ⟨hx1, ?_⟩, hx2⟩
          rw [decide_eq_true_iff]
          intro hxx
          exact hl ((decide_eq_true_iff.mp hx2).symm.trans hxx).symm
      simp only [Step.apply, List.mem_filter, PendingAt, readStep, hevlen, reduceCtorEq, hl]
      constructor
      · intro h
        obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp ((hfind_eq _).mp h)
        refine Or.inl ⟨w', hh', ee', by omega, hev', hw3, hl3, fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
          exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩, ?_, ?_, ?_, ?_⟩
        · first
          | exact hl
          | (intro h
             exact hl (Ev.drainDev.inj h))
        · first
          | exact trivial
          | (intro h
             cases h)
        · intro d h
          simp only [readStep, reduceCtorEq] at h
        · intro h' e' v'
          exact Or.inl (fun hh => by cases hh)
      · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
        · exact (hfind_eq _).mpr (ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3, fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩⟩⟩)
        · cases heq
end Gabbro.Core.AB
