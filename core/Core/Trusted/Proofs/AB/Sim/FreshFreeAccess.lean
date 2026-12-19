module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Appended-step case of `freshFree_iff`: access. -/
theorem freshFree_append_access {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {via : Cap} {ev : Event} {authBy : Option Msg} {dstep : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (hcov : CovInv (readRun (State.empty dom dur) [] run))
    (hdurS : ((State.empty dom dur).after run).durRegion = dur)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.access c via ev authBy dstep)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.access c via ev authBy dstep)).devPending.find? (fun p => p.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.access c via ev authBy dstep))
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hevlen' := hevlen
    have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.access c via ev authBy dstep)]) domB dur).Updates
          (readRun (State.empty dom dur) [] run).length l ↔
        ev.kind.writes = true ∧ ev.loc = l := by
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
      constructor
      · intro hU
        rcases hU with (⟨hh, e', a', d', hev', hw', hl'⟩ | ⟨l', w', hh, ee, hev', -, -, -, -, -⟩) |
          (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
           ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
        · obtain ⟨-, -, -, -⟩ := Option.some.inj (hevlen'.symm.trans hev')
          exact ⟨hw', hl'⟩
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
    · simp only [Step.apply, hw, ↓reduceIte, List.mem_filter, ih1, hupd, readStep, hevlen', reduceCtorEq]
      constructor
      · rintro ⟨hold1, hold2⟩
        refine Or.inl ⟨hold1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_,
          fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h),
          fun _ _ _ _ _ _ _ _ => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at *)⟩
        · intro _ hU
          exact (decide_eq_true_iff.mp hold2) hU.2.symm
      · rintro (⟨holdF, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · refine ⟨holdF, ?_⟩
          apply decide_eq_true
          intro hloc
          exact hcl1 (fun l' hl' => by simp only [hevlen', readStep, Option.some.injEq, reduceCtorEq] at hl')
            (Or.inl (Or.inl ⟨toHandle via, _, _, _, hevlen', hw, hloc.symm⟩))
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · have hrf : ev.kind.writes = false := by
        cases h : ev.kind.writes with
        | false => rfl
        | true => exact absurd h hw
      simp only [Step.apply, hrf, ↓reduceIte, ih1, hupd, readStep, hevlen', reduceCtorEq]
      constructor
      · intro hold
        refine Or.inl ⟨hold, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_,
          fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h),
          fun _ _ _ _ _ _ _ _ => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at *)⟩
        · intro _ hU
          simp only [hrf, Bool.false_eq_true, false_and] at hU
      · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
          d', ly', shp', content', heq, -, -, -⟩)
        · exact holdF
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
  ·
    simp only [Step.apply, ih2, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
    constructor
    · intro h
      obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
      refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, by simp [readStep], by simp [readStep], by intro d; simp [readStep]⟩
      · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
        exact ⟨hh', ee', by rw [hpt w' (by omega)]; exact hev', hw3, hl3⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rwa [hpt k (by omega)] at h1
        · rwa [hpt k (by omega)] at h2
        · intro d
          have := h3 d
          rwa [hpt k (by omega)] at this
    · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
      · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', by rwa [hpt w' (by omega)] at hev'; exact hev', hw3, hl3⟩,
          fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
              fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
      · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

/-- Appended-step case of `freshFree_iff`: devWrite. -/
theorem freshFree_append_devWrite {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {c : Ctx} {via : Cap} {ev : Event}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.devWrite c via ev)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.devWrite c via ev)).devPending.find? (fun p => p.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.devWrite c via ev))
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    have hupd : ¬ (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.devWrite c via ev)]) domB dur).Updates
          (readRun (State.empty dom dur) [] run).length l := by
      intro hU
      have hevlen' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.devWrite c via ev)]) domB dur).event
          (readRun (State.empty dom dur) [] run).length =
          some (.devWrite (toHandle via) ev) := hevlen
      unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults at hU
      simp only [hevlen', reduceCtorEq, or_false, false_or, exists_false, Execution.FreshAt, Execution.ResetsAt] at hU
      rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
        (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
         ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
      · simp at hev'
      · simp at hev'
      · simp at hev'
      · simp at hev'
      · simp at hF
      · simp at hR
      · simp at hfv
    simp only [Step.apply, ih1, hupd, readStep, hevlen, reduceCtorEq]
    tauto

  ·
    by_cases hl : ev.loc = l
    · have hmsr' : memorySafeAt ((State.empty dom dur).after run) (.devWrite c via ev) := hmsr
      have hwk : ev.kind = .write := hmsr'
      simp only [Step.apply, hl, List.find?_cons, decide_eq_true_eq, reduceCtorEq, ih2, PendingAt, readStep, hevlen]
      constructor
      · intro _
        exact Or.inr ⟨toHandle via, ev, rfl, by simp [AccessKind.writes, hwk], hl⟩
      · rintro (⟨-, -, -, -⟩ | ⟨hh, ee, heq, hw3, hl3⟩)
        · simp [hl, readStep] at heq
        · simp [hl] at hl3
          rw [hl] at hl3
          simp [hl3] at heq
          exact (by simp : (ev.loc = l → ev.loc = l) hl3).elim
    · simp only [Step.apply, hl, List.find?_cons, decide_eq_false, ih2, PendingAt, readStep, hevlen,
        reduceCtorEq]
      constructor
      · intro h
        obtain ⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩ := ih2.mpr h
        refine Or.inl ⟨⟨w', by omega, ⟨hh', ee', by rw [hpt w' (by omega)]; exact hev', hw3, hl3⟩, ?_⟩, ?_, ?_, ?_⟩
        · intro k hk1 hk2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
          · obtain ⟨h1, h2, h3⟩ := hclearx k hk1 hlt
            refine ⟨?_, ?_, ?_⟩
            · rwa [hpt k hlt] at h1
            · rwa [hpt k hlt] at h2
            · intro d
              have := h3 d
              rwa [hpt k hlt] at this
          · refine ⟨?_, ?_, ?_⟩
            · rw [hevlen]
              exact fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h
            · rw [hevlen]
              exact fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h
            · intro d
              rw [hevlen]
              exact fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h
        · simp [readStep]
        · simp [readStep]
        · intro d
          simp [readStep]
      · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
        · exact ih2.mp ⟨w', by omega, ⟨hh', ee', by rwa [hpt w' (by omega)] at hev'; exact hev', hw3, hl3⟩, fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
              fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
          rw [← heq] at hl3
          exact absurd hl3 hl

/-- Appended-step case of `freshFree_iff`: drainDev. -/
theorem freshFree_append_drainDev {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : List Step} {l : Loc}
    {l0 : Loc}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.loc = l)) ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)]) domB
      (readRun (State.empty dom dur) [] run).length) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.drainDev l0)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)]) domB dur).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.drainDev l0)).devPending.find? (fun p => p.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)])[a]? = (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)) := by
    show ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0)])[(readRun (State.empty dom dur) [] run).length]? =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDev l0))
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [freshIn_append herase, pending_append]
  constructor
  ·
    by_cases hl : l0 = l
    · subst hl
      by_cases hfind : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.loc = l) = none
      · simp only [Step.apply, hfind, ih1, readStep, Execution.Updates, Execution.WritesAt,
          Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
        constructor
        · intro hold
          refine Or.inl ⟨hold, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
          · intro hdrain hU
            simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt,
              Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq] at hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · simp at hev'
            · obtain ⟨rfl, -, -, -, -, -⟩ := Option.some.inj hev'
              have hpend : PendingAt (readRun (State.empty dom dur) [] run)
                  (readRun (State.empty dom dur) [] run).length l :=
                ih2.mpr (by simp [hfind])
              obtain ⟨w', hw', ⟨hhx, eex, hevx, hw3, hlx⟩, hclearx⟩ := hpend
              exact (hclearx w' (by omega) hlt).elim
            · simp at hev'
            · simp at hev'
            · simp at hF
            · simp at hR
            · simp at hfv
          · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
            simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
          · intro l' heq' hl' w' hh' ee' hev'' hw' hloc' hwlt
            by_cases hcl : ∃ k, w' < k ∧ k < (readRun (State.empty dom dur) [] run).length ∧
                ((readRun (State.empty dom dur) [] run)[k]? = some (.drainDev l) ∨
                  (readRun (State.empty dom dur) [] run)[k]? = some .crash ∨
                  ∃ d, (readRun (State.empty dom dur) [] run)[k]? = some (.resetDev d))
            · exact hcl
            · exfalso
              apply ih2.mp (s := ((State.empty dom dur).after run)) (l := l) |>.mpr
              exact ⟨w', hwlt, ⟨hh', ee', hev'', hw', hloc'⟩, fun k hk1 hk2 => by
                have hk3 : ¬ (((readRun (State.empty dom dur) [] run)[k]? = some (.drainDev l)) ∨
                    ((readRun (State.empty dom dur) [] run)[k]? = some .crash) ∨
                    ∃ d, (readRun (State.empty dom dur) [] run)[k]? = some (.resetDev d)) :=
                  fun h => hcl ⟨k, hk1, hk2, h⟩
                simp only [not_or] at hk3
                exact hk3⟩
        · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
          · exact holdF
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      · simp only [Step.apply, hfind, ih1, readStep, Execution.Updates, Execution.WritesAt,
          Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
          Option.isSome_iff_ne_none]
        constructor
        · intro hold
          exact absurd hold (by simp)
        · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
          · obtain ⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩ : PendingAt (readRun (State.empty dom dur) [] run)
                (readRun (State.empty dom dur) [] run).length l :=
              ih2.mpr (by simp [hfind])
            exact absurd ⟨w', hwlt, ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩ (by simp [hfind] at hfind ⊢; exact hfind)
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
        Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq, ih2]
      tauto
  ·
    by_cases hl : l₀ = l
    · subst hl
      simp only [Step.apply, List.find?_eq_none, List.mem_filter, PendingAt, readStep, hevlen, ih2,
        reduceCtorEq]
      constructor
      · intro h
        exact absurd h (by simp)
      · rintro (⟨⟨w', hw', -, hclearx⟩, hne1, -, -⟩ | ⟨hh, ee, heq, -, -⟩)
        · exact absurd rfl hne1
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · simp only [Step.apply, List.find?_eq_none, List.mem_filter, ih2, PendingAt, readStep, hevlen,
        reduceCtorEq, hl]
      constructor
      · intro h
        refine Or.inl ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨w', hw', hdev, hclearx⟩ := h
          exact ⟨w', by omega, hdev, fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
              fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
        · simp [readStep, hl]
        · simp [readStep]
        · intro d
          simp [readStep]
      · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
        · refine ⟨w', by omega, ⟨hh', ee', by rwa [hpt w' (by omega)] at hev'; exact hev', hw3, hl3⟩, fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
              fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

end Gabbro.Core.AB
