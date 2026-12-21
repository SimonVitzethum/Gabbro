module

public import Core.Trusted.Proofs.AB.Agree.Protocol
public import Core.Trusted.Proofs.AB.StepHbFree
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbA
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbB

/-
  A's happens-before on the steps of a run is part of B's happens-before on its reading. Program order is
  program order, since a faithful step is read as an event of its context, and every synchronisation edge of
  A is an edge of B: a free hands its memory to an allocation that overlaps the cell its last allocation at
  that base created, which is the cell of the freed handle in a memory-safe run, and an acquiring read sees a
  releasing write when no step between them can change what it sees, which is the update B finds visible.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A queued device write is the one a drain of its word takes: it stays the first pending entry
    at its word until the drain, when no later device write at its word, no drain of its word and
    no crash intervenes (a flush filters only the translation cache, never the queue). -/
theorem devPending_find_of_devWrite {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    {w j : Nat} {c2 : Ctx} {v2 : Cap} {E2 : Event} {l : Loc} (hR : RunOk decl hw dom dR run)
    (hrw : run[w]? = some (.devWrite c2 v2 E2)) (hl2 : E2.loc = l)
    (hwj : w < j) (hjlen : j ≤ run.length)
    (hno : ∀ k, w < k → k < j → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash)
    (hnoR : ∀ k, w < k → k < j → ∀ d, run[k]? ≠ some (.resetDev d))
    (hlatest : ∀ k, w < k → k < j → ∀ c v e, run[k]? = some (.devWrite c v e) →
      e.loc ≠ l ∨ ∃ k', k < k' ∧ k' < j ∧ (run[k']? = some (.drainDev l) ∨ run[k']? = some .crash ∨
        (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val')))
    (hnoTo : ∀ k, w < k → k < j → ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨
      ¬(v' = v2 ∧ e' = E2)) :
    ((State.empty dom dR).after (run.take j)).devPending.find? (fun p => p.2.2.loc = l) =
      some (c2, v2, E2) := by
  have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
  have hstepw : run[w] = .devWrite c2 v2 E2 :=
    Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
  have hf2 : E2.ctx = c2 := by
    have hf := allSteps_at (hR.guar.faithful hR.coh) hwlen
    rw [hstepw] at hf
    exact hf.1
  have hmem : ∀ m, w < m → m ≤ j →
      (∀ k, w < k → k < m → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash) →
      (∀ k, w < k → k < m → ∀ d, run[k]? ≠ some (.resetDev d)) →
      (∀ k, w < k → k < m → ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨
        ¬(v' = v2 ∧ e' = E2)) →
      (c2, v2, E2) ∈ ((State.empty dom dR).after (run.take m)).devPending := by
    intro m hwm
    induction m, hwm using Nat.le_induction with
    | base =>
      intro _ _ _ _
      rw [after_succ _ run hwlen, hstepw]
      exact List.mem_cons_self
    | succ m hm ih =>
      intro _ hno hnoR hnoTo
      have hmlen : m < run.length := by omega
      have hmem := ih (by omega) (fun k hk1 hk2 => hno k hk1 (by omega))
        (fun k hk1 hk2 => hnoR k hk1 (by omega)) (fun k hk1 hk2 => hnoTo k hk1 (by omega))
      rw [after_succ _ run hmlen]
      generalize hstep : run[m] = st
      cases st with
      | devWrite c3 v3 E3 =>
        exact List.mem_cons_of_mem _ hmem
      | drainDev l0 =>
        by_cases hl0 : l0 = l
        · subst hl0
          exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).1
        · simp only [Step.apply, List.mem_filter]
          refine ⟨hmem, ?_⟩
          exact decide_eq_true (by rw [hl2]; exact fun hh => hl0 hh.symm)
      | drainDevTo c3 v3 ev3 val3 =>
        have hnpair : ¬(v3 = v2 ∧ ev3 = E2) := by
          rcases hnoTo m (by omega) (by omega) c3 v3 ev3 val3 with hne | hnp
          · exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) hne
          · exact hnp
        simp only [Step.apply, List.mem_filter]
        refine ⟨hmem, ?_⟩
        by_cases h1 : v2 = v3
        · by_cases h2 : E2.same ev3 = true
          · exact absurd ⟨h1.symm, (Event.same_eq h2).symm⟩ hnpair
          · cases hsame : E2.same ev3 with
            | false => simp only [hsame, Bool.and_false, Bool.not_false]
            | true => exact absurd hsame h2
        · simp only [decide_eq_false h1, Bool.false_and, Bool.not_false]
      | crash =>
        exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).2
      | resetDev dd =>
        exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hnoR m (by omega) (by omega) dd)
      | _ => exact hmem
  have hmemj : (c2, v2, E2) ∈ ((State.empty dom dR).after (run.take j)).devPending :=
    hmem j (by omega) (Nat.le_refl j) hno hnoR hnoTo
  obtain ⟨hvis, -, hsegall⟩ := vis_run dom run hR.guar.memorySafe
    (fun snap => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
    (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) j hjlen
  obtain ⟨-, -, hw22, -⟩ := hsegall (c2, v2, E2) hmemj
  have hfullw : (readRun (State.empty dom dR) [] run)[w]? =
      some (.devWrite (toHandle v2) E2) := by
    rw [reading_at_step hrw]
    simp only [readStep]
  have hwP : (readRun (State.empty dom dR) [] (run.take j))[w]? =
      some (.devWrite (toHandle v2) E2) := by
    by_cases hjlt : j < run.length
    · exact (prefix_get hjlt w (by
        rw [readRun_take_length _ _ hjlen]; exact hwj)).symm.trans hfullw
    · have hjeq : j = run.length := by omega
      subst hjeq
      rwa [List.take_of_length_le (Nat.le_refl _)]
  have hseg : (queueOf (readRun (State.empty dom dR) [] (run.take j))).find?
      (fun q => q.2.loc = l) = some (v2, E2) := by
    apply segment_find_of_queueOf_rev hwP hw22 hl2
    · intro k hk1 hk2
      have hk2j : k < j := by
        rwa [readRun_take_length _ _ hjlen] at hk2
      have hklen : k < run.length := by omega
      unfold consumesEntryAt
      cases hevkj : (readRun (State.empty dom dR) [] (run.take j))[k]? with
      | none => rfl
      | some x =>
        cases x with
        | drainDev l'' =>
          by_cases hl'' : l'' = E2.loc
          · subst hl''
            obtain ⟨hklenT, hstep⟩ := reading_at hevkj
            revert hstep
            generalize hst : (run.take j)[k] = st
            intro hstep
            cases st with
            | drainDev l3 =>
              simp only [readStep] at hstep
              injection hstep with hl3
              subst hl3
              rw [hl2] at hst
              exact absurd (by
                rw [← List.getElem?_take_of_lt hk2j, List.getElem?_eq_getElem hklenT, hst])
                (hno k hk1 hk2j).1
            | _ =>
              simp only [readStep, reduceCtorEq] at hstep
          · simp only [hevkj, decide_eq_false hl'']
        | crash =>
          obtain ⟨hklenT, hstep⟩ := reading_at hevkj
          revert hstep
          generalize hst : (run.take j)[k] = st
          intro hstep
          cases st with
          | crash =>
            exact absurd (by
              rw [← List.getElem?_take_of_lt hk2j, List.getElem?_eq_getElem hklenT, hst])
              (hno k hk1 hk2j).2
          | _ =>
            simp only [readStep, reduceCtorEq] at hstep
        | resetDev d =>
          obtain ⟨hklenT, hstep⟩ := reading_at hevkj
          revert hstep
          generalize hst : (run.take j)[k] = st
          intro hstep
          cases st with
          | resetDev d3 =>
            simp only [readStep] at hstep
            injection hstep with hd3
            subst hd3
            exact absurd (by
              rw [← List.getElem?_take_of_lt hk2j, List.getElem?_eq_getElem hklenT, hst])
              (hnoR k hk1 hk2j d)
          | _ =>
            simp only [readStep, reduceCtorEq] at hstep
        | drainDevTo h'' e'' v'' =>
          by_cases h1' : h'' = toHandle v2
          · by_cases h2' : e'' = E2
            · subst h1'
              subst h2'
              obtain ⟨hklenT, hstep⟩ := reading_at hevkj
              revert hstep
              generalize hst : (run.take j)[k] = st
              intro hstep
              cases st with
              | drainDevTo c3 v3 E3 val3 =>
                simp only [readStep] at hstep
                injection hstep with hh3 he3 hv3
                have hv32 : v2 = v3 := by
                  have hcc := congrArg capOfHandle hh3
                  simpa only [capOfHandle_toHandle] using hcc
                rcases hnoTo k hk1 hk2j c3 v3 E3 val3 with hne | hnp
                · exact absurd (by
                    rw [← List.getElem?_take_of_lt hk2j, List.getElem?_eq_getElem hklenT, hst]) hne
                · exact (hnp ⟨hv32.symm, he3.symm⟩).elim
              | _ =>
                simp only [readStep, reduceCtorEq] at hstep
            · have hs : e''.same E2 = false := by
                cases hs : e''.same E2 with
                | false => rfl
                | true => exact absurd (Event.same_eq hs) h2'
              simp only [hevkj, decide_eq_true h1', hs, Bool.true_and]
          · simp only [hevkj, decide_eq_false h1', Bool.false_and]
        | _ => rfl
    · intro w' h' e' hw1 hw2 hev' hwr' hloc'
      have hw2' : w' < j := by
        rwa [readRun_take_length _ _ hjlen] at hw2
      have h1 : (readRun (State.empty dom dR) [] run)[w']? = some (.devWrite h' e') := by
        by_cases hjlt : j < run.length
        · exact (prefix_get hjlt w' (by
            rw [readRun_take_length _ _ hjlen]; exact hw2')).trans hev'
        · have hjeq : j = run.length := by omega
          subst hjeq
          rwa [List.take_of_length_le (Nat.le_refl _)] at hev'
      obtain ⟨hulen, hstep⟩ := reading_at h1
      cases hru : run[w'] with
      | devWrite c3 v3 E3 =>
        rw [hru] at hstep
        simp only [readStep] at hstep
        injection hstep with hh3 he3
        subst he3
        have hv3 : v3 = capOfHandle h' := by
          have hcc := congrArg capOfHandle hh3.symm
          simpa only [capOfHandle_toHandle] using hcc
        subst hv3
        have hstep' : run[w']? = some (.devWrite c3 (capOfHandle h') e') := by
          rw [List.getElem?_eq_getElem hulen, hru]
        rcases hlatest w' hw1 hw2' c3 (capOfHandle h') e' hstep' with hh | ⟨k', hk1', hk2', hk3'⟩
        · exact absurd hloc' hh
        · have htake : (readRun (State.empty dom dR) [] (run.take j))[k']? =
              (readRun (State.empty dom dR) [] run)[k']? := by
            by_cases hjlt : j < run.length
            · exact (prefix_get hjlt k' (by
                rw [readRun_take_length _ _ hjlen]; exact hk2')).symm
            · have hjeq : j = run.length := by omega
              subst hjeq
              rw [List.take_of_length_le (Nat.le_refl _)]
          have hfull : ∀ {s : Step} {y : Ev}, run[k']? = some s →
              readStep ((State.empty dom dR).after (run.take k'))
                (readRun (State.empty dom dR) [] (run.take k')) s = y →
              (readRun (State.empty dom dR) [] (run.take j))[k']? = some y := by
            intro s y hs hy
            rw [htake, reading_at_step hs, hy]
          refine ⟨k', hk1', by rw [readRun_take_length _ _ hjlen]; exact hk2', ?_⟩
          unfold consumesEntryAt
          rcases hk3' with hd | hc | ⟨d, hd⟩ | ⟨c', val', hd⟩
          · simp only [hfull hd rfl, readStep, decide_eq_true hloc'.symm]
          · simp only [hfull hc rfl, readStep]
          · simp only [hfull hd rfl, readStep]
          · simp only [hfull hd rfl, readStep, toHandle_capOfHandle, Event.same_self, Bool.and_true,
              decide_eq_true (show h' = h' from rfl)]
            rfl
      | _ =>
        rw [hru] at hstep
        simp only [readStep, reduceCtorEq] at hstep
  rw [← hvis.queue] at hseg
  simp only [List.find?_map, Function.comp_def] at hseg
  cases hf : ((State.empty dom dR).after (run.take j)).devPending.find?
      (fun p => p.2.2.loc = l) with
  | none => rw [hf] at hseg; cases hseg
  | some p =>
    rw [hf] at hseg
    simp only [Option.map_some] at hseg
    have hpair := Option.some.inj hseg
    injection hpair with hp21 hp22
    have hp1 : p.1 = c2 := by
      have hctxp : p.2.2.ctx = p.1 :=
        devPending_ctx_take hR j hjlen p (List.mem_of_find?_eq_some hf)
      rw [hp22, hf2] at hctxp
      exact hctxp.symm
    have hpeq : p = (c2, v2, E2) := by
      obtain ⟨p1, p2, p3⟩ := p
      dsimp only [] at hp21 hp22 hp1 ⊢
      subst hp21
      subst hp22
      subst hp1
      rfl
    rw [hpeq]

end Gabbro.Core.AB
