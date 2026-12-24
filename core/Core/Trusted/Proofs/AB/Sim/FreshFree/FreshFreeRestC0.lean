module

public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAlloc
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAccess
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRestB
public import Core.Trusted.Proofs.AB.Inv.FreshFreeRestCBase

/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic




variable {ua : Nat → Nat}

/-- The appended step's event stands at the append index in the reading. -/
theorem append_event_length {dom : Ctx → Domain} {dur : Option (Nat × Nat)}
    {domB : Ctx → Nat} {run : List Step} {c : Ctx} {via : Cap} {ev : Event} {v : Nat} :
    (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).event
      (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)) := by
  show ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)])[(readRun (State.empty dom dur) [] run).length]? =
    some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
      (.drainDevTo c via ev v))
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem?_singleton, if_true]

/-- The named entry is pending in the reading up to the landed drain that names it. -/
theorem pendingDevWriteAt_append_drainDevTo {dom : Ctx → Domain} {dur : Option (Nat × Nat)}
    {domB : Ctx → Nat} {run : List Step} {c : Ctx} {via : Cap} {ev : Event} {v : Nat} {w0 : Nat}
    (hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
      ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[a]? = (readRun (State.empty dom dur) [] run)[a]?)
    (hw0 : (readRun (State.empty dom dur) [] run)[w0]? = some (.devWrite (toHandle via) ev))
    (hw0w : ev.kind.writes = true)
    (hw0lt : w0 < (readRun (State.empty dom dur) [] run).length)
    (hseg0 : ∀ k, w0 < k → k < (readRun (State.empty dom dur) [] run).length →
      (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDev ev.loc) ∧
      (readRun (State.empty dom dur) [] run)[k]? ≠ some .crash ∧
      (∀ d, (readRun (State.empty dom dur) [] run)[k]? ≠ some (.resetDev d)) ∧
      ∀ h' e' v', (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDevTo h' e' v') ∨
        ¬(h' = toHandle via ∧ e' = ev) ∨
        identAlive (fun j => (readRun (State.empty dom dur) [] run)[j]?) ev.loc (toHandle via) ev w0 (k + 1) = true) :
    pendingDevWriteAt (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).event ev.loc w0
      (readRun (State.empty dom dur) [] run).length (toHandle via) ev := by
  refine ⟨?_, hw0w, rfl, hw0lt, fun k hk1 hk2 => ⟨?_, ?_, ?_⟩, ?_⟩
  · show ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[w0]? = some (.devWrite (toHandle via) ev)
    rw [hpt w0 hw0lt]
    exact hw0
  · show ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[k]? ≠ some (.drainDev ev.loc)
    rw [hpt k (by omega)]
    exact (hseg0 k hk1 hk2).1
  · show ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[k]? ≠ some .crash
    rw [hpt k (by omega)]
    exact (hseg0 k hk1 hk2).2.1
  · intro d
    show ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[k]? ≠ some (.resetDev d)
    rw [hpt k (by omega)]
    exact (hseg0 k hk1 hk2).2.2.1 d
  · have haliveRun : identAlive (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?)
        ev.loc (toHandle via) ev w0 (readRun (State.empty dom dur) [] run).length = true :=
      identAlive_of_segment (entry := (0, via, ev)) hw0 hseg0
    unfold identAlive at haliveRun ⊢
    rw [identState_congr (f := (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).event)
      (g := fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?) (fun j hj => hpt j hj)]
    exact haliveRun

/-- The fresh-content half of the appended drainDevTo case: the drain removes its word from
    `freshFree` exactly when the appended reading loses the update there. -/
theorem freshIn_append_drainDevTo {dom : Ctx → Domain} {dur : Option (Nat × Nat)}
    {domB : Ctx → Nat} {run : List Step} {l : Loc} {c : Ctx} {via : Cap} {ev : Event} {v : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)]) domB (readRun (State.empty dom dur) [] run).length)
    (hevlen : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).event
      (readRun (State.empty dom dur) [] run).length =
      some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)))
    (hupd : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).Updates
      (readRun (State.empty dom dur) [] run).length ev.loc) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.drainDevTo c via ev v)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  rw [freshIn_append_other (fun _ _ _ _ h => by cases h) herase]
  · by_cases hl : ev.loc = l
    · constructor
      · intro hold
        simp only [Step.apply, List.mem_filter, decide_eq_true_eq] at hold
        exact (hold.2 hl.symm).elim
      · intro hF
        rcases hF with ⟨-, -, -, h4, -, -⟩ |
          ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩
        · exact (h4 (fun l' hl' => by
            simp only [readStep, Option.some.injEq, reduceCtorEq] at hl')
            (by rw [← hl]; exact hupd)).elim
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · constructor
      · intro hold
        have hold' : l ∈ ((State.empty dom dur).after run).freshFree ∧ l ≠ ev.loc := by
          simpa only [Step.apply, List.mem_filter, decide_eq_true_eq] using hold
        refine Or.inl ⟨ih1.mp hold'.1, fun h => by
          simp only [readStep, Option.some.injEq, reduceCtorEq] at h,
          fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h, ?_, ?_, ?_⟩
        · intro _ hU
          simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults] at hU
          rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩ |
            ⟨hh, ee, vv, ww, hev', hll, -⟩ | ⟨l', vv, hev', -⟩) |
            (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
             ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · have h2 := hevlen.symm.trans hev'
            simp only [readStep, Option.some.injEq, Ev.drainDevTo.injEq] at h2
            obtain ⟨-, h2ee, -⟩ := h2
            rw [← h2ee] at hll
            exact hl hll
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
            exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
            exact absurd (hevlen.symm.trans hev')
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · exact absurd (hevlen.symm.trans hfv)
              (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
        · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
          simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
        · intro l' heq' _
          simp only [readStep, Option.some.injEq, reduceCtorEq] at heq'
      · rintro (⟨holdF, -, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
        · simp only [Step.apply, List.mem_filter, decide_eq_true_eq]
          exact ⟨ih1.mpr holdF, fun h => hl h.symm⟩
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq

end Gabbro.Core.AB
