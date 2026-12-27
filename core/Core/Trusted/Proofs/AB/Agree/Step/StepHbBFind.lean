module

public import Core.Trusted.Proofs.AB.Agree.Protocol
public import Core.Trusted.Proofs.AB.StepHbFree
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbA
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbB
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbB2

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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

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
        (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val') ∧
          identAlive (fun k => (run[k]?).bind Step.evOf) l (toHandle v) e k (k' + 1) = false))
    (hnoTo : ∀ k, w < k → k < j → ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨
      ¬(v' = v2 ∧ e' = E2) ∨
      identAlive (fun k => (run[k]?).bind Step.evOf) E2.loc (toHandle v2) E2 w (k + 1) = true) :
    ((State.empty dom dR).after (run.take j)).devPending.find? (fun p => p.2.2.loc = l) =
      some (c2, v2, E2) := by
  have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
  have hstepw : run[w] = .devWrite c2 v2 E2 :=
    Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
  have hf2 : E2.ctx = c2 := by
    have hf := allSteps_at (hR.guar.faithful hR.coh) hwlen
    rw [hstepw] at hf
    exact hf.1
  obtain ⟨hvis, -, -⟩ := vis_run dom run hR.guar.memorySafe (hR.guar.faithful hR.coh)
    (fun snap => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
    (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) j hjlen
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
  have hwrites2 : E2.kind.writes = true := by
    have hf := allSteps_at hR.guar.memorySafe hwlen
    rw [hstepw] at hf
    rw [hf.1]; rfl
  have haliveKey : ∀ u, w < u → u ≤ j →
        identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) E2.loc (toHandle v2) E2 w u = true := by
        intro u
        induction u with
        | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
        | succ u ih =>
          intro hu hu2
          by_cases huw : u = w
          · subst huw
            exact identAlive_posting hwP
          · have hwu : w < u := by omega
            have ih' := ih hwu (by omega)
            have hult : u < j := by omega
            have hc1 := (hno u hwu hult).1
            have hc2 := (hno u hwu hult).2
            have hc3 := hnoR u hwu hult
            have hc4 := hnoTo u hwu hult
            unfold identAlive at ih' ⊢
            rw [identState_succ]
            cases hevK : (readRun (State.empty dom dR) [] (run.take j))[u]? with
            | none =>
              simp only [identStep, hevK]
              exact ih'
            | some x =>
              cases x with
              | devWrite h'' e'' =>
                by_cases hid : (decide (h'' = toHandle v2) && e''.same E2) = true
                · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                    decide_eq_false (show ¬u = w by omega), Bool.or_false]
                  exact ih'
                · have hnf : (decide (h'' = toHandle v2) && e''.same E2) = false := by
                    rw [← Bool.not_eq_true]; exact hid
                  simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                  exact ih'
              | drainDevTo h'' e'' v' =>
                obtain ⟨hklen, hstep⟩ := reading_at hevK
                revert hstep
                generalize hst : (run.take j)[u] = st
                intro hstep
                cases st with
                | drainDevTo c2 v2' e2 val2 =>
                  simp only [readStep] at hstep
                  injection hstep with hh2 he2 hv2
                  rcases hc4 c2 v2' e2 val2 with h1 | h1 | h1
                  · exact absurd (by rw [← List.getElem?_take_of_lt hult, List.getElem?_eq_getElem hklen, hst]) h1
                  · have hnf : (decide (h'' = toHandle v2) && e''.same E2) = false := by
                      rw [← Bool.not_eq_true]
                      intro htrue
                      rw [Bool.and_eq_true] at htrue
                      apply h1
                      refine ⟨?_, he2.symm.trans (Event.same_eq htrue.2 : e'' = E2)⟩
                      have hcc := congrArg capOfHandle (hh2.symm.trans (decide_eq_true_iff.mp htrue.1))
                      simpa only [capOfHandle_toHandle] using hcc
                    simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                    exact ih'
                  · have halT : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) E2.loc (toHandle v2) E2 w (u + 1) = true := by
                      unfold identAlive at h1 ⊢
                      rw [identState_congr (f := fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
                        (g := (readX dom dR (fun _ => 0) run).event) (fun a2 ha2 => by
                          have ha2lt : a2 < u + 1 := ha2
                          by_cases hjlt : j < run.length
                          · exact (prefix_get hjlt a2 (by
                            rw [readRun_take_length _ _ hjlen]; omega)).symm
                          · have hjeq : j = run.length := by omega
                            subst hjeq
                            simp only [List.take_of_length_le (Nat.le_refl _), readX, Execution.ofList]), ← identState_evOf_readX]
                      exact h1
                    by_cases hnm : (decide (h'' = toHandle v2) && e''.same E2) = true
                    · have h2 := halT
                      unfold identAlive at h2
                      rw [identState_succ] at h2
                      have hcpos : 0 < (identState (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?) E2.loc (toHandle v2) E2 w u).1 := by
                        by_contra hc
                        simp only [identStep, hevK, hnm, eq_self_iff_true, ite_true, if_neg hc] at h2
                        exact absurd h2 (by decide)
                      simp only [identStep, hevK, hnm, eq_self_iff_true, ite_true, if_pos hcpos, Prod.snd]
                      exact ih'
                    · have hnf : (decide (h'' = toHandle v2) && e''.same E2) = false := by
                        rw [← Bool.not_eq_true]; exact hnm
                      simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                      exact ih'
                | _ =>
                  simp only [readStep, reduceCtorEq] at hstep
              | drainDev l'' =>
                by_cases hl'' : l'' = E2.loc
                · subst hl''
                  obtain ⟨hklen, hstep⟩ := reading_at hevK
                  revert hstep
                  generalize hst : (run.take j)[u] = st
                  intro hstep
                  cases st with
                  | drainDev l' =>
                    simp only [readStep] at hstep
                    injection hstep with hl2
                    subst hl2
                    exact absurd (by rw [← List.getElem?_take_of_lt hult, List.getElem?_eq_getElem hklen, hst, hl2]) hc1
                  | _ =>
                    simp only [readStep, reduceCtorEq] at hstep
                · simp only [identStep, hevK, hl'', if_false]
                  exact ih'
              | crash =>
                obtain ⟨hklen, hstep⟩ := reading_at hevK
                revert hstep
                generalize hst : (run.take j)[u] = st
                intro hstep
                cases st with
                | crash =>
                  exact absurd (by rw [← List.getElem?_take_of_lt hult, List.getElem?_eq_getElem hklen, hst]) hc2
                | _ =>
                  simp only [readStep, reduceCtorEq] at hstep
              | resetDev d' =>
                obtain ⟨hklen, hstep⟩ := reading_at hevK
                revert hstep
                generalize hst : (run.take j)[u] = st
                intro hstep
                cases st with
                | resetDev d'' =>
                  simp only [readStep] at hstep
                  injection hstep with hd2
                  subst hd2
                  exact absurd (by rw [← List.getElem?_take_of_lt hult, List.getElem?_eq_getElem hklen, hst]) (hc3 d')
                | _ =>
                  simp only [readStep, reduceCtorEq] at hstep
              | _ =>
                simp only [identStep, hevK]
                exact ih'
  have hseg : (queueOf (readRun (State.empty dom dR) [] (run.take j))).find?
      (fun q => q.2.loc = l) = some (v2, E2) := by
    apply segment_find_of_queueOf_rev hwP hwrites2 hl2
    · intro k hk1 hk2
      have hk2j : k < j := by
        rwa [readRun_take_length _ _ hjlen] at hk2
      unfold consumesEntryAt
      simp only [haliveKey (k + 1) (by omega) (by omega), Bool.not_true]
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
          · unfold identAlive
            rw [identState_succ]
            simp only [identStep, hfull hd rfl, readStep, hloc', eq_self_iff_true, if_true, Bool.not_false]
          · unfold identAlive
            rw [identState_succ]
            simp only [identStep, hfull hc rfl, readStep, Bool.not_false]
          · unfold identAlive
            rw [identState_succ]
            simp only [identStep, hfull hd rfl, readStep, Bool.not_false]
          · have htake2 : (readRun (State.empty dom dR) [] (run.take j))[k']? =
              some (.drainDevTo h' e' val') := by
              have h1 := hfull hd.1 rfl
              simpa only [readStep, toHandle_capOfHandle] using h1
            have hid' : identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
              e'.loc h' e' w' (k' + 1) = false := by
              rw [hloc']
              unfold identAlive at hd ⊢
              rw [toHandle_capOfHandle] at hd
              rw [identState_congr (f := fun j_1 => (readRun (State.empty dom dR) [] (run.take j))[j_1]?)
                (g := (readX dom dR (fun _ => 0) run).event) (fun a2 ha2 => by
                  by_cases hjlt : j < run.length
                  · exact (prefix_get hjlt a2 (by
                    have h2 : a2 < (readRun (State.empty dom dR) [] (run.take j)).length := by
                      rw [readRun_take_length _ _ hjlen]; omega
                    exact h2)).symm
                  · have hjeq : j = run.length := by omega
                    subst hjeq
                    simp only [List.take_of_length_le (Nat.le_refl _), readX, Execution.ofList])]
              rw [← identState_evOf_readX]
              exact hd.2
            simp only [hid', Bool.not_false]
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
        devPending_ctx_take hR.fit j hjlen p (List.mem_of_find?_eq_some hf)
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
