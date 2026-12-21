module

public import Core.Trusted.Proofs.AB.Inv.Visible
public import Core.Trusted.Proofs.AB.Inv.VisStepA

/-
  The landed-drain case of `visInv_point`, split out of `VisStepB` for size.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The word and durable contents of `l` after a landed drain of its queued device write follow
    the updates of the events read so far. -/
theorem visInv_point_drainDevTo {s : State} {evs : List Ev} {c : Ctx} {via : Cap} {ev : Event} {v : Nat}
    (hv : VisInv s evs) (hcov : CovInv evs)
    (hdto : ∃ w, evs[w]? = some (.devWrite (toHandle via) ev) ∧ ev.kind.writes = true ∧
      ∀ k, w < k → k < evs.length → evs[k]? ≠ some (.drainDev ev.loc) ∧ evs[k]? ≠ some .crash ∧
        (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
        ∀ h' e' v', evs[k]? ≠ some (.drainDevTo h' e' v') ∨ ¬(h' = toHandle via ∧ e' = ev))
    (l : Loc) :
    (Step.apply s (.drainDevTo c via ev v)).word l =
        valueIn l (evs ++ [readStep s evs (.drainDevTo c via ev v)])
          (visibleUpdate s.durRegion (evs ++ [readStep s evs (.drainDevTo c via ev v)]) l) ∧
      (Step.apply s (.drainDevTo c via ev v)).durable l =
        valueIn l (evs ++ [readStep s evs (.drainDevTo c via ev v)])
          (durableUpdate s.durRegion (evs ++ [readStep s evs (.drainDevTo c via ev v)]) l) := by
  by_cases hl : l = ev.loc
  · subst hl
    obtain ⟨w, hw, hwr, hseg⟩ := hdto
    have hlt : w < evs.length := (List.getElem?_eq_some_iff.mp hw).1
    have hdtrue : drainedAt (evs ++ [readStep s evs (.drainDevTo c via ev v)]) ev.loc
        evs.length = true := by
      unfold drainedAt
      rw [get_snoc_eq]
      simp only [readStep]
      simp only [Bool.and_eq_true]
      refine ⟨⟨hwr, rfl⟩, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_range.mpr hlt, ?_⟩
      rw [get_snoc_lt hlt, hw]
      dsimp only
      have hsame : ev.same ev = true := by cases ev <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self]
      rw [decide_eq_true (rfl : toHandle via = toHandle via), hsame, hwr,
        decide_eq_true (rfl : ev.loc = ev.loc)]
      simp only [Bool.true_and]
      apply List.all_eq_true.mpr
      intro k hk
      rw [List.mem_range] at hk
      by_cases hkw : w < k
      · simp only [decide_eq_true hkw, Bool.true_and]
        unfold consumesEntryAt
        rw [get_snoc_lt hk]
        cases hev' : evs[k]? with
        | none => rfl
        | some x =>
          cases x with
          | drainDev l'' =>
            dsimp only
            by_cases hl'' : l'' = ev.loc
            · subst hl''
              exact absurd hev' (hseg k hkw hk).1
            · simp only [decide_eq_false hl'', Bool.not_false]
          | drainDevTo h' e' v' =>
            dsimp only
            rcases (hseg k hkw hk).2.2.2 h' e' v' with h1 | h1
            · exact absurd hev' h1
            · rw [Bool.not_eq_true']
              by_cases hh1 : h' = toHandle via
              · rw [decide_eq_true hh1, Bool.true_and]
                cases hcase : e'.same ev with
                | false => rfl
                | true => exact absurd (Event.same_eq hcase) (fun hh2 => h1 ⟨hh1, hh2⟩)
              · rw [decide_eq_false hh1, Bool.false_and]
          | crash => exact absurd hev' (hseg k hkw hk).2.1
          | resetDev d' => exact absurd hev' ((hseg k hkw hk).2.2.1 d')
          | _ => rfl
      · simp only [decide_eq_false hkw, Bool.false_and, Bool.not_false]
    rw [snoc_update_visible (by rw [hdtrue, Bool.or_true]) (keepsIn_last_of rfl),
      snoc_write_durable hcov (by simp only [setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, readStep, Bool.false_or]) rfl]
    refine ⟨?_, ?_⟩
    · show (if ev.loc = ev.loc then v else s.word ev.loc) = _
      rw [if_pos rfl]
      simp only [valueIn, get_snoc_eq, readStep]
    · show s.durable ev.loc = _
      rw [valueIn_snoc (fun u h => durableUpdate_lt h)]
      exact hv.durable ev.loc
  · refine vis_keep hv hcov ?_ ?_ (Or.inl ?_) ?_ rfl rfl
    · show (if l = ev.loc then v else s.word l) = s.word l
      rw [if_neg hl]
    · rfl
    · simp only [updatesIn_last, readStep, setsIn, zeroesIn_last, faultsIn_last, undWritesIn_last, Bool.false_or]
    · unfold drainedAt
      rw [get_snoc_eq]
      simp only [readStep]
      show (ev.kind.writes && decide (ev.loc = l) && _) = false
      rw [decide_eq_false (fun h => hl h.symm)]
      simp only [Bool.and_false, Bool.false_and]

end Gabbro.Core.AB
