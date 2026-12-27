module

public import Core.Trusted.Proofs.AB.Agree.Step.StepHb
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbBFind
public import Core.Trusted.Proofs.AB.Agree.Once

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A grant or share of the reading is one of the run, to the same context. -/
theorem run_give_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c d : Ctx} {h : Handle}
    (he : (∃ a shp, (readX dom dR ua run).event k = some (.grant c d h a shp)) ∨
      ∃ shp, (readX dom dR ua run).event k = some (.share c d h shp)) :
    ∃ cap a' shp', run[k]? = some (.grant c d cap a' shp') ∨
      ∃ shp', run[k]? = some (.share c d cap shp') := by
  rcases he with ⟨a, shp, he⟩ | ⟨shp, he⟩
  all_goals
    obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
    rw [List.getElem?_eq_getElem hk]
    revert hs
    generalize run[k] = st
    intro hs
    cases st with
    | grant c' d' cap a' shp' => cases hs <;> exact ⟨cap, a', shp, Or.inl rfl⟩
    | share c' d' cap shp2 => cases hs <;> exact ⟨cap, none, 0, Or.inr ⟨shp, rfl⟩⟩
    | _ => cases hs

/-- A forced exit of the reading is one of the run, of the same context. -/
theorem run_preempt_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c₀ d : Ctx} {hs : List Handle}
    (he : (readX dom dR ua run).event k = some (.preempt c₀ d hs shp)) : run[k]? = some (.preempt c₀ d shp) := by
  obtain ⟨hk, hst⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hst
  generalize run[k] = st
  intro hst
  cases st with
  | preempt a b =>
    cases hst
    rfl
  | _ => cases hst

/-- The reading of a race-free run of A is race-free. -/
theorem agree_raceFree {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.RaceFree (readX dom dR ua run) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hloc hwr hmeet hat
    obtain ⟨c1, v1, E1, a1', d1', hri, hl1, hc1, hk1, ho1, hp1⟩ := run_access_of hi
    obtain ⟨c2, v2, E2, a2', d2', hrj, hl2, hc2, hk2, ho2, hp2⟩ := run_access_of hj
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inl ⟨c1, v1, E1, a1', d1', c2, v2, E2, a2', d2', hri, hrj,
          ⟨by rw [← hl1, ← hl2]; exact hloc, by rw [← hc1, ← hc2]; exact hctx, by rw [← hk1, ← hk2]; exact hwr,
            by rw [← hp1, ← hp2]; exact hmeet⟩, ?_, hij, hji⟩)
        rw [← ho1, ← ho2]
        refine hat.imp_right fun h => h.imp_right fun ⟨h1, h2, h3⟩ => ⟨by rw [← hp1, ← hp2]; exact h1, ?_, ?_⟩
        · rw [← hc1]; exact startedAt_read hR h2 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
        · rw [← hc2]; exact startedAt_read hR h3 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hrj).1)
  · intro i j h e a d l w h' e' hi hj hloc hctx' hnew
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash, hnoR⟩ := hnew
    obtain ⟨c1, v1, E1, a1', d1', hri, hl1, hc1, hk1, ho1⟩ := run_access_of hi
    have hrj : run[j]? = some (.drainDev l) := run_drain_of hj
    obtain ⟨c2, v2, E2, hrw, -, hl2, hc2, hk2, ho2⟩ := run_devWrite_of hev'
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hjlen : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
    have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
    have hstepi : run[i] = .access c1 v1 E1 a1' d1' :=
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hri)
    have hstepw : run[w] = .devWrite c2 v2 E2 :=
      Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
    have hf1 : E1.ctx = c1 := by
      have hf := allSteps_at (hR.guar.faithful hR.coh) hil
      rw [hstepi] at hf
      exact hf.1
    have hf2 : E2.ctx = c2 := by
      have hf := allSteps_at (hR.guar.faithful hR.coh) hwlen
      rw [hstepw] at hf
      exact hf.1
    have hlatest' : ∀ k, w < k → k < j → ∀ c v e, run[k]? = some (.devWrite c v e) →
        e.loc ≠ l ∨ ∃ k', k < k' ∧ k' < j ∧ (run[k']? = some (.drainDev l) ∨ run[k']? = some .crash ∨
          (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val') ∧ identAlive (fun k => (run[k]?).bind Step.evOf) l (toHandle v) e k (k' + 1) = false) := by
      intro k hk1 hk2 c v e hk3
      have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms
      rcases hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms.1]; rfl) with hh | ⟨k', hk1', hk2', hk3'⟩
      · exact Or.inl hh
      · refine Or.inr ⟨k', hk1', hk2', ?_⟩
        rcases hk3' with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
        · exact Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | drainDev l'' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hl'
              subst hl'
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep)
        · exact Or.inr (Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hc
            cases hru : run[k'] with
            | crash => rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | resetDev d' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hd2
              subst hd2
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          obtain ⟨hklen, hstep⟩ := reading_at hd.1
          cases hru : run[k'] with
          | drainDevTo c'' v'' e'' val'' =>
            rw [hru] at hstep
            simp only [readStep] at hstep
            injection hstep with hh2 he2 hv2
            subst he2
            subst hv2
            have hv2' : v'' = v := by
              have hcc := congrArg capOfHandle hh2.symm
              simpa only [capOfHandle_toHandle] using hcc
            subst hv2'
            exact ⟨c'', v', by rw [List.getElem?_eq_getElem hklen, hru], by
              unfold identAlive at hd ⊢
              rw [identState_evOf_readX]
              exact hd.2⟩
          | _ =>
            rw [hru] at hstep
            simp only [readStep, reduceCtorEq] at hstep
    have hh' : h' = toHandle v2 ∧ e' = E2 := by
      have h1 : (readRun (State.empty dom dR) [] run)[w]? = some (.devWrite (toHandle v2) E2) := by
        rw [reading_at_step hrw]
        simp only [readStep]
      have h2 : (readX dom dR ua run).event w = some (.devWrite (toHandle v2) E2) := h1
      rw [hev'] at h2
      have hpair := Option.some.inj h2
      injection hpair with hh2 he2
      exact ⟨hh2, he2⟩
    have hnoTo' : ∀ k, w < k → k < j → ∀ (c' : Ctx) (v' : Cap) (e' : Event) (val' : Nat),
        run[k]? ≠ some (.drainDevTo c' v' e' val') ∨ ¬(v' = v2 ∧ e' = E2) ∨
        identAlive (fun k => (run[k]?).bind Step.evOf) E2.loc (toHandle v2) E2 w (k + 1) = true := by
      intro k hk1 hk2 c' v' e'' val'
      by_cases hnm : v' = v2 ∧ e'' = E2
      · refine Or.inr (Or.inr ?_)
        have hal : identAlive (readX dom dR ua run).event l h' e' w (k + 1) = true :=
          identAlive_antitone (by omega) (by omega) hnoR.2
        unfold identAlive at hal ⊢
        rw [← hh'.1, ← hh'.2, hloc', identState_evOf_readX]
        exact hal
      · exact Or.inr (Or.inl hnm)
    have hpend : ((State.empty dom dR).after (run.take j)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hR hrw (hl2.symm.trans hloc') hwlt (Nat.le_of_lt hjlen)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR.1 k hk1 hk2 d (ev_of_run hk3)) hlatest' hnoTo'
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c1, v1, E1, a1', d1', l, c2, v2, E2, hri, hrj, hl1.symm.trans hloc, ?_, hpend, hl2.symm.trans hloc', hij, hji⟩))))))))))
        exact fun hh => hctx' (by rw [hc2, hf2, hc1, hf1, hh])
  · intro i j l w h' e' h e a d hi hj hloc hctx' hnew
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash, hnoR⟩ := hnew
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨c1, v1, E1, a1', d1', hrj, hl1, hc1, hk1, ho1⟩ := run_access_of hj
    obtain ⟨c2, v2, E2, hrw, -, hl2, hc2, hk2, ho2⟩ := run_devWrite_of hev'
    have hjlen : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
    have hilen : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
    have hstepj : run[j] = .access c1 v1 E1 a1' d1' :=
      Option.some.inj ((List.getElem?_eq_getElem hjlen).symm.trans hrj)
    have hstepw : run[w] = .devWrite c2 v2 E2 :=
      Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
    have hf1 : E1.ctx = c1 := by
      have hf := allSteps_at (hR.guar.faithful hR.coh) hjlen
      rw [hstepj] at hf
      exact hf.1
    have hf2 : E2.ctx = c2 := by
      have hf := allSteps_at (hR.guar.faithful hR.coh) hwlen
      rw [hstepw] at hf
      exact hf.1
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) →
        e.loc ≠ l ∨ ∃ k', k < k' ∧ k' < i ∧ (run[k']? = some (.drainDev l) ∨ run[k']? = some .crash ∨
          (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val') ∧ identAlive (fun k => (run[k]?).bind Step.evOf) l (toHandle v) e k (k' + 1) = false) := by
      intro k hk1 hk2 c v e hk3
      have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms
      rcases hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms.1]; rfl) with hh | ⟨k', hk1', hk2', hk3'⟩
      · exact Or.inl hh
      · refine Or.inr ⟨k', hk1', hk2', ?_⟩
        rcases hk3' with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
        · exact Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | drainDev l'' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hl'
              subst hl'
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep)
        · exact Or.inr (Or.inl (by
            obtain ⟨hklen, hstep⟩ := reading_at hc
            cases hru : run[k'] with
            | crash => rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by
            obtain ⟨hklen, hstep⟩ := reading_at hd
            cases hru : run[k'] with
            | resetDev d' =>
              rw [hru] at hstep
              simp only [readStep] at hstep
              injection hstep with hd2
              subst hd2
              rw [List.getElem?_eq_getElem hklen, hru]
            | _ =>
              rw [hru] at hstep
              simp only [readStep, reduceCtorEq] at hstep⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          obtain ⟨hklen, hstep⟩ := reading_at hd.1
          cases hru : run[k'] with
          | drainDevTo c'' v'' e'' val'' =>
            rw [hru] at hstep
            simp only [readStep] at hstep
            injection hstep with hh2 he2 hv2
            subst he2
            subst hv2
            have hv2' : v'' = v := by
              have hcc := congrArg capOfHandle hh2.symm
              simpa only [capOfHandle_toHandle] using hcc
            subst hv2'
            exact ⟨c'', v', by rw [List.getElem?_eq_getElem hklen, hru], by
              unfold identAlive at hd ⊢
              rw [identState_evOf_readX]
              exact hd.2⟩
          | _ =>
            rw [hru] at hstep
            simp only [readStep, reduceCtorEq] at hstep
    have hh' : h' = toHandle v2 ∧ e' = E2 := by
      have h1 : (readRun (State.empty dom dR) [] run)[w]? = some (.devWrite (toHandle v2) E2) := by
        rw [reading_at_step hrw]
        simp only [readStep]
      have h2 : (readX dom dR ua run).event w = some (.devWrite (toHandle v2) E2) := h1
      rw [hev'] at h2
      have hpair := Option.some.inj h2
      injection hpair with hh2 he2
      exact ⟨hh2, he2⟩
    have hnoTo' : ∀ k, w < k → k < i → ∀ (c' : Ctx) (v' : Cap) (e' : Event) (val' : Nat),
        run[k]? ≠ some (.drainDevTo c' v' e' val') ∨ ¬(v' = v2 ∧ e' = E2) ∨
        identAlive (fun k => (run[k]?).bind Step.evOf) E2.loc (toHandle v2) E2 w (k + 1) = true := by
      intro k hk1 hk2 c' v' e'' val'
      by_cases hnm : v' = v2 ∧ e'' = E2
      · refine Or.inr (Or.inr ?_)
        have hal : identAlive (readX dom dR ua run).event l h' e' w (k + 1) = true :=
          identAlive_antitone (by omega) (by omega) hnoR.2
        unfold identAlive at hal ⊢
        rw [← hh'.1, ← hh'.2, hloc', identState_evOf_readX]
        exact hal
      · exact Or.inr (Or.inl hnm)
    have hpend : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hR hrw (hl2.symm.trans hloc') hwlt (Nat.le_of_lt hilen)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR.1 k hk1 hk2 d (ev_of_run hk3)) hlatest' hnoTo'
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨l, c2, v2, E2, c1, v1, E1, a1', d1', hri, hrj, hl1.symm.trans hloc, ?_, hpend, hl2.symm.trans hloc', hij, hji⟩)))))))))))
        exact fun hh => hctx' (by rw [hc2, hf2, hc1, hf1, hh])
  · intro i j h e a d h' e' v w hi hj hloc hctx' hpend
    obtain ⟨c1, v1, E1, a1', d1', hri, hl1, hc1, hk1, ho1⟩ := run_access_of hi
    have hf1 : E1.ctx = c1 := by
      have hilen : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
      have hf := allSteps_at (hR.guar.faithful hR.coh) hilen
      rw [show run[i] = .access c1 v1 E1 a1' d1' from
        Option.some.inj ((List.getElem?_eq_getElem hilen).symm.trans hri)] at hf
      exact hf.1
    obtain ⟨hjlen, hstep⟩ := reading_at hj
    cases hrj : run[j] with
    | drainDevTo c'' v'' e'' val =>
      rw [hrj] at hstep
      simp only [readStep] at hstep
      injection hstep with hh' he' hv'
      subst he'
      have hms := allSteps_at hR.guar.memorySafe hjlen
      rw [hrj] at hms
      by_cases hij : StepHb run i j
      · exact Or.inl (stepHb_read hR hij)
      · by_cases hji : StepHb run j i
        · exact Or.inr (stepHb_read hR hji)
        · exfalso
          have hctxk : e'.ctx = c'' :=
            devPending_ctx_take hR.fit j (Nat.le_of_lt hjlen) (c'', v'', e') hms.1
          refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c1, v1, E1, a1', d1', c'', v'', e', val, hri, by rw [List.getElem?_eq_getElem hjlen, hrj],
            hl1.symm.trans hloc, (fun h => hctx' (hctxk.trans (h.trans (hf1.symm.trans hc1.symm)))), hms.1, hij, hji⟩))))))))))))))
    | _ =>
      rw [hrj] at hstep
      simp only [readStep] at hstep
      cases hstep
  · intro i j h' e' v w h e a d hi hj hloc hctx' hpend
    obtain ⟨hilen, hstep⟩ := reading_at hi
    cases hri : run[i] with
    | drainDevTo c'' v'' e'' val =>
      rw [hri] at hstep
      simp only [readStep] at hstep
      injection hstep with hh' he' hv'
      subst he'
      obtain ⟨c1, v1, E1, a1', d1', hrj, hl1, hc1, hk1, ho1⟩ := run_access_of hj
      have hf1 : E1.ctx = c1 := by
        have hjlen2 : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
        have hf := allSteps_at (hR.guar.faithful hR.coh) hjlen2
        rw [show run[j] = .access c1 v1 E1 a1' d1' from
          Option.some.inj ((List.getElem?_eq_getElem hjlen2).symm.trans hrj)] at hf
        exact hf.1
      have hms := allSteps_at hR.guar.memorySafe hilen
      rw [hri] at hms
      by_cases hij : StepHb run i j
      · exact Or.inl (stepHb_read hR hij)
      · by_cases hji : StepHb run j i
        · exact Or.inr (stepHb_read hR hji)
        · exfalso
          have hctxk : e'.ctx = c'' :=
            devPending_ctx_take hR.fit i (Nat.le_of_lt hilen) (c'', v'', e') hms.1
          refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c'', v'', e', val, c1, v1, E1, a1', d1', by rw [List.getElem?_eq_getElem hilen, hri], hrj,
            hl1.symm.trans hloc, (fun h => hctx' (hctxk.trans (h.trans (hf1.symm.trans hc1.symm)))), hms.1, hij, hji⟩)))))))))))))))
    | _ =>
      rw [hri] at hstep
      simp only [readStep] at hstep
      cases hstep

end Gabbro.Core.AB
