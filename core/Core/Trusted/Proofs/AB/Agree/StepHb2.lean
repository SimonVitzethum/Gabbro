module

public import Core.Trusted.Proofs.AB.Agree.Protocol

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A device write of the reading is the reading of a device-write step with the same address,
    context, kind, order and generation. -/
theorem run_devWrite_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event}
    (he : (readX dom dR run).event k = some (.devWrite h e)) :
    ∃ c v E, run[k]? = some (.devWrite c v E) ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧ e.kind = E.kind ∧
      e.order = E.order ∧ e.gen = E.gen := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | devWrite c v E =>
    injection hs with _ he'
    subst he'
    exact ⟨c, v, E, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A drain of the reading is the reading of a drain step. -/
theorem run_drain_of {dom : Ctx → Domain} {run : Run} {k : Nat} {l : Loc}
    (he : (readX dom dR run).event k = some (.drainDev l)) : run[k]? = some (.drainDev l) := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | drainDev l' =>
    injection hs with hl'
    subst hl'
    rfl
  | _ => cases hs

/-- A queued device write stays queued until its drain or a crash: no drain of its word and no
    crash between the write and the bound, and no flush of its window by its context. -/
theorem devPending_of_devWrite {dom : Ctx → Domain} {run : Run} {w j : Nat} {c2 : Ctx} {v2 : Cap}
    {E2 : Event} {l : Loc} (hrw : run[w]? = some (.devWrite c2 v2 E2)) (hl2 : E2.loc = l)
    (hwj : w < j) (hjlen : j ≤ run.length)
    (hno : ∀ k, w < k → k < j → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash ∧
      run[k]? ≠ some (.flushDev c2 l E2.gen)) :
    (c2, v2, E2) ∈ ((State.empty dom dR).after (run.take j)).devPending := by
  have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
  have hle : ∀ m, w + 1 ≤ m → m ≤ j →
      (∀ k, w < k → k < m → run[k]? ≠ some (.drainDev l) ∧ run[k]? ≠ some .crash ∧
        run[k]? ≠ some (.flushDev c2 l E2.gen)) →
      (c2, v2, E2) ∈ ((State.empty dom dR).after (run.take m)).devPending := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _ _
      have hrw' : run[w] = .devWrite c2 v2 E2 :=
        Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
      rw [after_succ _ run hwlen, hrw']
      exact List.Mem.head _
    | succ m hm1 ih =>
      intro hmj hno
      have hmem := ih (by omega) (fun k hk1 hk2 => hno k hk1 (by omega))
      have hmlen : m < run.length := by omega
      rw [after_succ _ run hmlen]
      revert hmem
      generalize hstep : run[m] = st
      intro hmem
      cases st with
      | drainDev l0 =>
        by_cases hl0 : l0 = l
        · subst hl0
          exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).1
        · change (c2, v2, E2) ∈ (((State.empty dom dR).after (run.take m)).devPending.filter
            (fun p => p.2.2.loc ≠ l0))
          exact List.mem_filter.mpr ⟨hmem, by simp only [hl2]; exact decide_eq_true (Ne.symm hl0)⟩
      | crash =>
        exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep]) (hno m (by omega) (by omega)).2.1
      | flushDev cf' loc' gen' =>
        by_cases hfl : c2 = cf' ∧ E2.loc = loc' ∧ E2.gen = gen'
        · obtain ⟨rfl, rfl, rfl⟩ := hfl
          exact absurd (by rw [List.getElem?_eq_getElem hmlen, hstep, hl2]) (hno m (by omega) (by omega)).2.2
        · change (c2, v2, E2) ∈ (((State.empty dom dR).after (run.take m)).devPending.filter
            (fun p => !(p.1 = cf' ∧ p.2.1 = loc' ∧ p.2.2.1 = gen')))
          exact List.mem_filter.mpr ⟨hmem, by rw [decide_eq_false hfl]⟩
      | devWrite c3 v3 E3 =>
        exact List.mem_cons_of_mem _ hmem
      | _ => exact hmem
  exact hle j (by omega) (Nat.le_refl j) hno

/-- The reading of a race-free run of A is race-free. -/
theorem agree_raceFree {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.RaceFree (readX dom dR run) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hloc hwr hat
    obtain ⟨c1, v1, E1, a1', d1', hri, hl1, hc1, hk1, ho1⟩ := run_access_of hi
    obtain ⟨c2, v2, E2, a2', d2', hrj, hl2, hc2, hk2, ho2⟩ := run_access_of hj
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inl ⟨c1, v1, E1, a1', d1', c2, v2, E2, a2', d2', hri, hrj,
          ⟨by rw [← hl1, ← hl2]; exact hloc, by rw [← hc1, ← hc2]; exact hctx, by rw [← hk1, ← hk2]; exact hwr⟩,
          by rw [← ho1, ← ho2]; exact hat, hij, hji⟩)
  · intro i j h e a d l w h' e' hi hj hloc hctx' hloc' hev' hw'w hwlt hlatest hnodrain hnocrash hnoflush
    obtain ⟨c1, v1, E1, a1', d1', hri, hl1, hc1, hk1, ho1⟩ := run_access_of hi
    have hrj : run[j]? = some (.drainDev l) := run_drain_of hj
    obtain ⟨c2, v2, E2, hrw, hl2, hc2, hk2, ho2, hg2'⟩ := run_devWrite_of hev'
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hjlen : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
    have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
    have hstepi : run[i] = .access c1 v1 E1 a1' d1' :=
      Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hri)
    have hstepw : run[w] = .devWrite c2 v2 E2 :=
      Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
    have hf1 : E1.ctx = c1 := by
      have hf := allSteps_at hR.guar.faithful hil
      rw [hstepi] at hf
      exact hf.1
    have hf2 : E2.ctx = c2 := by
      have hf := allSteps_at hR.guar.faithful hwlen
      rw [hstepw] at hf
      exact hf.1
    have hpend : (c2, v2, E2) ∈ ((State.empty dom dR).after (run.take j)).devPending :=
      devPending_of_devWrite hrw hl2 hwlt (Nat.le_of_lt hjlen) (fun k hk1 hk2 =>
        ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnoflush k hk1 hk2 (by rw [hc2, hf2, hg2']; exact ev_of_run hk3)⟩)
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c1, v1, E1, a1', d1', l, c2, v2, E2, hri, hrj, hl1.symm.trans hloc, ?_, hpend, hl2, hij, hji⟩))))))))))
        exact fun hh => hctx' (by rw [hc2, hf2, hc1, hf1, hh])
  · intro i j l w h' e' h e a d hi hj hloc hctx' hloc' hev' hw'w hwlt hlatest hnodrain hnocrash hnoflush
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨c1, v1, E1, a1', d1', hrj, hl1, hc1, hk1, ho1⟩ := run_access_of hj
    obtain ⟨c2, v2, E2, hrw, hl2, hc2, hk2, ho2, hg2'⟩ := run_devWrite_of hev'
    have hjlen : j < run.length := (List.getElem?_eq_some_iff.mp hrj).1
    have hilen : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hwlen : w < run.length := (List.getElem?_eq_some_iff.mp hrw).1
    have hstepj : run[j] = .access c1 v1 E1 a1' d1' :=
      Option.some.inj ((List.getElem?_eq_getElem hjlen).symm.trans hrj)
    have hstepw : run[w] = .devWrite c2 v2 E2 :=
      Option.some.inj ((List.getElem?_eq_getElem hwlen).symm.trans hrw)
    have hf1 : E1.ctx = c1 := by
      have hf := allSteps_at hR.guar.faithful hjlen
      rw [hstepj] at hf
      exact hf.1
    have hf2 : E2.ctx = c2 := by
      have hf := allSteps_at hR.guar.faithful hwlen
      rw [hstepw] at hf
      exact hf.1
    have hpend : (c2, v2, E2) ∈ ((State.empty dom dR).after (run.take i)).devPending :=
      devPending_of_devWrite hrw hl2 hwlt (Nat.le_of_lt hilen) (fun k hk1 hk2 =>
        ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnoflush k hk1 hk2 (by rw [hc2, hf2, hg2']; exact ev_of_run hk3)⟩)
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨l, c2, v2, E2, c1, v1, E1, a1', d1', hri, hrj, hl1.symm.trans hloc, ?_, hpend, hl2, hij, hji⟩)))))))))))
        exact fun hh => hctx' (by rw [hc2, hf2, hc1, hf1, hh])

end Gabbro.Core.AB
