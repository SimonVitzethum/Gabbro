module

public import Core.Trusted.Proofs.AB.Agree.Step.StepHb

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Every synchronisation edge of A between two steps is a happens-before edge of the reading. -/
theorem stepSync_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : stepSync run i j) : Hb (readX dom dR run) i j := by
  obtain ⟨hij, h⟩ := h
  rcases h with ⟨c, c', l, r, hI, hJ, hno⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', _shp, hI, hJ, hnoc⟩ | ⟨⟨s, hI⟩, hJ⟩ |
    ⟨hI, s, hJ⟩ | ⟨c, q, m, hI, hJ, hq⟩ |     ⟨c, cap, d, shp, b, s, a, asz, hI, hJ, hai, ha, hno, h1, h2⟩ |
    ⟨c, c', l, hI, hJ⟩ |     ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, hw, hrel, hacq, _, hk, hloc, hblk⟩ |
    ⟨c, c', s, _shp, hJ, hI, hgive, hnoc⟩ | ⟨c, c', c'', _shp, hI, hJ, hnoc⟩ |
    ⟨c, v, e, a, d, c', h, _shp, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, c', h, _shp, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, a, shp, c', h, _shp2, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, dd, shp, c', h, _shp2, hI, hJ, hloc, hgen, hc0, hnospawn, hnoc⟩ |
    ⟨c, v, e, l, hI, hJ, hloc, hlatest, hnodrain, hnoc⟩
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', l, r, ev_of_run hI, ev_of_run hJ,
      fun k k1 k2 c'' r'' => ⟨fun he => (hno k k1 k2 c'' r'').1 (run_release_of (dR := dR) (dom := dom) he),
        fun he => (hno k k1 k2 c'' r'').2 (run_acquire_of (dR := dR) (dom := dom) he)⟩⟩⟩))
  · have hil : i < run.length := (List.getElem?_eq_some_iff.mp hI).1
    have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
    by_cases hcr : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
    · obtain ⟨k, hik, hkj, hk⟩ := hcr
      have hkB := (crash_reading (dR := dR) (dom := dom)).mp hk
      have hsome : ∀ n, n < run.length → ((readRun (State.empty dom dR) [] run)[n]?).isSome = true :=
        fun n hn => isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
      exact Hb.trans (hb_to_crash hik (hsome i (by omega)) hkB)
        (hb_from_crash hkj hkB (hsome j (by omega)))
    ·
      have hconf := allSteps_at hR.guar.confinement hil
      have hI' : run[i] = .spawn c c' d :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
      rw [hI'] at hconf
      change ((State.empty dom dR).after (run.take i)).started c' = false at hconf
      have hc0 : c' ≠ 0 := fun hc' => by
        rw [hc', started_zero dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i
          (Nat.le_of_lt hil)] at hconf
        cases hconf
      have hof : s.ofHw = false := by
        cases s with
        | crash => exact (hc0 hs.symm).elim
        | fault l v => exact (hc0 hs.symm).elim
        | noise cell w => exact (hc0 hs.symm).elim
        | writeBack l => exact (hc0 hs.symm).elim
        | drainDev l => exact (hc0 hs.symm).elim
        | undRead _ => exact (hc0 hs.symm).elim
        | undWrite _ _ => exact (hc0 hs.symm).elim
        | copyOut _ => exact (hc0 hs.symm).elim
        | physObs _ => exact (hc0 hs.symm).elim
        | restore _ => exact (hc0 hs.symm).elim
        | _ => rfl
      exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨c, c', d, _, hij, ev_of_run hI, ev_of_run hJ, (ctx_of_run hR hJ).trans hs,
        by rw [readStep_ofHw]; exact hof⟩)))
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', _, ev_of_run hI, ev_of_run hJ, hij⟩))))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, ev_of_run hI⟩, ev_of_run hJ⟩)))⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ev_of_run hI, _, ev_of_run hJ⟩)))))))⟩))
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, q, _, ev_of_run hI, ev_of_run hJ, hq⟩))))))⟩))
  · exact freeAlloc_read hR hij hI hJ hai ha hno h1 h2
  · exact Hb.sw (Or.inr (Or.inl ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, ev_of_run hI, ev_of_run hJ⟩)))))))⟩))
  · have hjl : j < run.length := (List.getElem?_eq_some_iff.mp hJ).1
    rw [← hloc] at hblk
    have hvis := visible_read (dR := dR) (dom := dom) hij (Nat.le_of_lt hjl) hI hw hblk
    have hrf : (if e2.kind = .write then none else visibleUpdate ((State.empty dom dR).after (run.take j)).durRegion (readRun (State.empty dom dR) [] (run.take j)) e2.loc) =
        some i := by
      rw [if_neg hk, ← hloc]
      exact hvis
    exact Hb.sw (Or.inl ⟨_, _, _, _, _, _, _, _, ev_of_run hI, ev_of_run hJ, hw, hrel, hacq, hrf, hloc, hij⟩)
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, Or.inl ⟨c, c', _, _, _, ev_of_run hJ, ev_of_run hI, ?_⟩⟩)))))
    rcases hgive with ⟨hctx, hofhw⟩ | ⟨c₁, h, a, shp, rfl⟩ | ⟨c₁, h, shp, rfl⟩
    · exact Or.inl ⟨(ctx_of_run hR hI).trans hctx, by rw [readStep_ofHw]; exact hofhw⟩
    · exact Or.inr (Or.inl ⟨c₁, toHandle h, _, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨c₁, toHandle h, _, rfl⟩)
  · exact Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, Or.inr ⟨c, c', _, c'', _, ev_of_run hI, ev_of_run hJ⟩⟩)))))
  · have hctx : e.ctx = c := ctx_of_run hR hI
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, ev_of_run hI, ev_of_run hJ,
      hloc, hgen, hij, fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), ?_, ?_⟩))))))
    · intro h0
      exact hc0 (hctx.symm.trans h0)
    · intro hsp
      obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
      exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, by rwa [hctx] at hev⟩
  · have hctx : e.ctx = c := ctx_of_run hR hI
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, e, c', toHandle h, _,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), ?_, ?_⟩)))))))
    · intro h0
      exact hc0 (hctx.symm.trans h0)
    · intro hsp
      obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
      exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, by rwa [hctx] at hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, c, dd, _, shp, c', toHandle h, _,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), hc0, ?_⟩))))))))
    intro hsp
    obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
    exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, hev⟩
  · refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toHandle v, c, dd, shp, c', toHandle h, _,
      ev_of_run hI, ev_of_run hJ, hloc, hgen, hij,
      fun k k1 k2 hev => hnoc k k1 k2 ((crash_reading (dR := dR) (dom := dom)).mpr hev), hc0, ?_⟩)))))))))
    intro hsp
    obtain ⟨s, c₀, d, hsj, hev⟩ := hsp
    exact no_spawn_read (ctx := c) hnospawn ⟨s, c₀, d, hsj, hev⟩
  · have hwk : e.kind = .write := by
      have hil := (List.getElem?_eq_some_iff.mp hI).1
      have hms := allSteps_at hR.guar.memorySafe hil
      have hstep : run[i]'hil = .devWrite c v e :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hI)
      rw [hstep] at hms
      exact hms.1
    refine Hb.sw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨toHandle v, e, l, ⟨ev_of_run hI, by simp only [hwk, AccessKind.writes], hloc, hij,
      fun w' h' e' hw1 hw2 hev' _ => by
        obtain ⟨c', v', E', hrw, -, hl', -, -, -⟩ := run_devWrite_of hev'
        rw [hl']
        exact hlatest w' hw1 hw2 c' v' E' hrw,
      fun k hk1 hk2 hkEv => hnodrain k hk1 hk2 (run_drain_of hkEv),
      fun k hk1 hk2 hkEv => hnoc k hk1 hk2 ((crash_reading (dR := dR) (dom := dom)).mpr hkEv)⟩,
      ev_of_run hJ⟩)))))))))

/-- A's happens-before on the steps of a run is part of B's on its reading. -/
theorem stepHb_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i j : Nat} (h : StepHb run i j) : Hb (readX dom dR run) i j := by
  induction h with
  | po hij ha hb hc haf hbf =>
    exact Hb.po ⟨hij, _, _, ev_of_run ha, ev_of_run hb, by rw [ctx_of_run hR ha, ctx_of_run hR hb]; exact hc,
      by rw [readStep_ofHw]; exact haf, by rw [readStep_ofHw]; exact hbf⟩
  | sync hs => exact stepSync_read hR hs
  | trans _ _ ih1 ih2 => exact Hb.trans ih1 ih2

/-- In an execution of a text, the actor of a non-hardware event other than a crash whose context
    no spawn before a later index creates is an outside party: a context of the program other than
    `0` acts only after a spawn of it since the last crash (`ExecutionOf`), so it has no program
    events at all without a spawn. -/
theorem outside_of_no_spawn {code : Code} {hw : Hw} {outside device : Ctx → Bool}
    {clearance dom0 : Ctx → Nat} {x : Execution} (hE : ExecutionOf code hw outside device clearance dom0 x)
    {i j : Nat} {e : Ev} (he : x.event i = some e) (hctx : e.ctx ≠ 0) (hof : e.ofHw = false)
    (hij : i < j) (hno : ¬ ∃ s c₀ d, s < j ∧ x.event s = some (.spawn c₀ e.ctx d)) :
    outside e.ctx = true := by
  cases hb : outside e.ctx with
  | true => rfl
  | false =>
    have hWF := hE.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctxs, _⟩ := hE
    have hcE := hctxs e.ctx
    obtain ⟨evs, hEv, hcInfo⟩ := hcE
    have hmem : (i, e) ∈ evs := hEv.1 i e he (Or.inl ⟨rfl, hof⟩)
    have hne : e ≠ .crash := by
      intro hcr
      rw [hcr] at hctx
      exact hctx rfl
    obtain ⟨s, c₀, d, hsp, hhb, -⟩ := (hcInfo.1 hb).2.1 hctx (i, e) hmem hne
    exact (hno ⟨s, c₀, d, Nat.lt_trans (hWF.hbForward s i hhb) hij, hsp⟩).elim

/-- An access of the reading is the reading of an access step with the same address, context, kind and order. -/
theorem run_access_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : (readX dom dR run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ e.loc = E.loc ∧ e.ctx = E.ctx ∧ e.kind = E.kind ∧
      e.order = E.order := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with _ he' _ _
    subst he'
    exact ⟨c, v, E, a', d', rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases hs

/-- A grant or share of the reading is one of the run, to the same context. -/
theorem run_give_of {dom : Ctx → Domain} {run : Run} {k : Nat} {c d : Ctx} {h : Handle}
    (he : (∃ a shp, (readX dom dR run).event k = some (.grant c d h a shp)) ∨
      ∃ shp, (readX dom dR run).event k = some (.share c d h shp)) :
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
    (he : (readX dom dR run).event k = some (.preempt c₀ d hs shp)) : run[k]? = some (.preempt c₀ d shp) := by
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
  · intro i j h e a d l w h' e' hi hj hloc hctx' hnew
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash⟩ := hnew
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
      have hf := allSteps_at hR.guar.faithful hil
      rw [hstepi] at hf
      exact hf.1
    have hf2 : E2.ctx = c2 := by
      have hf := allSteps_at hR.guar.faithful hwlen
      rw [hstepw] at hf
      exact hf.1
    have hlatest' : ∀ k, w < k → k < j → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l := by
      intro k hk1 hk2 c v e hk3
      have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms
      exact hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms.1]; rfl)
    have hpend : ((State.empty dom dR).after (run.take j)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hrw (hl2.symm.trans hloc') hwlt (Nat.le_of_lt hjlen)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩) hlatest'
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c1, v1, E1, a1', d1', l, c2, v2, E2, hri, hrj, hl1.symm.trans hloc, ?_, hpend, hl2.symm.trans hloc', hij, hji⟩))))))))))
        exact fun hh => hctx' (by rw [hc2, hf2, hc1, hf1, hh])
  · intro i j l w h' e' h e a d hi hj hloc hctx' hnew
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash⟩ := hnew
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
      have hf := allSteps_at hR.guar.faithful hjlen
      rw [hstepj] at hf
      exact hf.1
    have hf2 : E2.ctx = c2 := by
      have hf := allSteps_at hR.guar.faithful hwlen
      rw [hstepw] at hf
      exact hf.1
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) → e.loc ≠ l := by
      intro k hk1 hk2 c v e hk3
      have hms := allSteps_at hR.guar.memorySafe (List.getElem?_eq_some_iff.mp hk3).1
      rw [show run[k] = .devWrite c v e from
        Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk3).1).symm.trans hk3)] at hms
      exact hlatest k (toHandle v) e hk1 hk2 (ev_of_run hk3) (by rw [hms.1]; rfl)
    have hpend : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hrw (hl2.symm.trans hloc') hwlt (Nat.le_of_lt hilen)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩) hlatest'
    by_cases hij : StepHb run i j
    · exact Or.inl (stepHb_read hR hij)
    · by_cases hji : StepHb run j i
      · exact Or.inr (stepHb_read hR hji)
      · exfalso
        refine hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨l, c2, v2, E2, c1, v1, E1, a1', d1', hri, hrj, hl1.symm.trans hloc, ?_, hpend, hl2.symm.trans hloc', hij, hji⟩)))))))))))
        exact fun hh => hctx' (by rw [hc2, hf2, hc1, hf1, hh])

end Gabbro.Core.AB
