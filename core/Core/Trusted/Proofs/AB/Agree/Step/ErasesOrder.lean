module
public import Core.Trusted.Proofs.AB.Agree.Step.Crash2Base
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbBFind
public import Core.Trusted.Proofs.AB.Agree.Once
/-!
  A and B order the same erasures: what A calls a race with an erase is one B's `ErasesOrdered` refuses. Both leave
  out the accesses and device writes of outside parties, which only the revoke after the erasure orders.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem run_access_cap_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (he : (readX dom dR ua run).event k = some (.access h e a d)) :
    ∃ c v E a' d', run[k]? = some (.access c v E a' d') ∧ toHandle v = h ∧ e.ctx = E.ctx := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | access c v E a' d' =>
    injection hs with hh he _ _
    exact ⟨c, v, E, a', d', rfl, hh.symm, by rw [he]⟩
  | _ => cases hs

/-- The step of A behind a device write of the reading carries the event itself. -/
theorem run_devWrite_cap_of {dom : Ctx → Domain} {run : Run} {k : Nat} {h : Handle} {e : Event}
    (he : (readX dom dR ua run).event k = some (.devWrite h e)) :
    ∃ c v, run[k]? = some (.devWrite c v e) ∧ toHandle v = h := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[k]? = _)
  rw [List.getElem?_eq_getElem hk]
  revert hs
  generalize run[k] = st
  intro hs
  cases st with
  | devWrite c v E =>
    injection hs with hh he
    subst he
    exact ⟨c, v, rfl, hh.symm⟩
  | _ => cases hs

/-- A device write by a context B finds started is one of a started context of A. -/
theorem devWrite_started {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {w : Nat} {c : Ctx} {v : Cap} {E : Event} (hrw : run[w]? = some (.devWrite c v E))
    (hst : (readX dom dR ua run).StartedAt E.ctx w) : ((State.empty dom dR).after (run.take w)).started c = true := by
  have hwl := (List.getElem?_eq_some_iff.mp hrw).1
  have hf := allSteps_at (hR.guar.faithful hR.coh) hwl
  rw [Option.some.inj ((List.getElem?_eq_getElem hwl).symm.trans hrw)] at hf
  have h := startedAt_read hR hst (Nat.le_of_lt hwl)
  rwa [show E.ctx = c from hf.1] at h

theorem readsMem_read {s : State} {evs : List Ev} {r : Step} {l : Loc} :
    (readStep s evs r).ReadsMem l ↔ r.ReadsMem l := by
  cases r with
  | crypto c key nonce p al d => cases nonce <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem writesMem_read {s : State} {evs : List Ev} {r : Step} {l : Loc} :
    (readStep s evs r).WritesMem l ↔ r.WritesMem l := by
  cases r <;> exact Iff.rfl

/-- The reading of a run of A orders every access with every erasure of its cell, and every word a comparison, a
    nonce or a wrap touches with every access or such step that writes it. -/
theorem agree_erasesOrdered {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ErasesOrdered (readX dom dR ua run) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h e a d c h' hi hj hst hnt hb hg
    obtain ⟨c1, v, E, a', d', hri, hv, heE⟩ := run_access_cap_of hi
    have hil := (List.getElem?_eq_some_iff.mp hri).1
    have hf := allSteps_at (hR.guar.faithful hR.coh) hil
    rw [Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hri)] at hf
    have hst' := startedAt_read hR hst (Nat.le_of_lt hil)
    rw [heE, show E.ctx = c1 from hf.1] at hst' hnt
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    refine Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c1, v, E, a', d', c, via, hri, hrj, hst', fun ht => hnt (takenOver_read ht), ?_, ?_, fun hs => hno (Or.inl (stepHb_read hR hs)),
        fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))
    · rw [← hvia, ← hv] at hb
      exact hb
    · rw [← hvia, ← hv] at hg
      exact hg
  · intro i j e l h2 e2 a2 d2 hi htouch hj hloc hcond
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    subst hsi
    obtain ⟨c2, v2, E2, a2', d2', hrj, hl2, _, hk2, _⟩ := run_access_of hj
    have htouch' : run[i].ReadsMem l ∨ run[i].WritesMem l := by
      rcases htouch with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    have hcond' : E2.kind.writes = true ∨ run[i].WritesMem l := by
      rcases hcond with hw | hw
      · left
        rw [← hk2]
        exact hw
      · exact Or.inr (writesMem_read.mp hw)
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨run[i], l, c2, v2, E2, a2', d2', List.getElem?_eq_getElem hki, htouch', hrj, hl2 ▸ hloc, hcond',
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))
  · intro i j e e' l hi hj hw ht hne
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    subst hsi hsj
    have ht' : run[j].ReadsMem l ∨ run[j].WritesMem l := by
      rcases ht with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨run[i], run[j], l, List.getElem?_eq_getElem hki, List.getElem?_eq_getElem hkj,
        writesMem_read.mp hw, ht', hne, fun hs => hno (Or.inl (stepHb_read hR hs)),
        fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))
  · intro i j e l c h hi htouch hj hl
    obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    subst hsi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    have htouch' : run[i].ReadsMem l ∨ run[i].WritesMem l := by
      rcases htouch with ht | ht
      · exact Or.inl (readsMem_read.mp ht)
      · exact Or.inr (writesMem_read.mp ht)
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR ua run).Covers (toHandle via) l := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase]; exact h1
      · rw [show (toHandle via).base = h.base from hbase]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl l).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨run[i], l, c, via, List.getElem?_eq_getElem hki, htouch', hrj, hr1,
        by rw [hcell]; exact hr2,
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩)))))))))
  · intro i j h e c h' hi hj hst hnt hb hg
    obtain ⟨c1, v1, E1, hri, hh1, hl1, hc1, hk1, ho1⟩ := run_devWrite_of hi
    have hst' := devWrite_started hR hri (hc1 ▸ hst)
    have hf := allSteps_at (hR.guar.faithful hR.coh) (List.getElem?_eq_some_iff.mp hri).1
    rw [Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hri).1).symm.trans hri)] at hf
    rw [hc1, show E1.ctx = c1 from hf.1] at hnt
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, v1, E1, c, via, hri, hrj, hst', fun ht => hnt (takenOver_read ht),
        (congrArg Handle.base hvia).trans (hb.trans (congrArg Handle.base hh1).symm),
        (congrArg Handle.gen hvia).trans (hg.trans (congrArg Handle.gen hh1).symm),
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))))))))
  · intro i j l w h' e' c h hi hj hnew hst hnt hl
    obtain ⟨hev', hw'w, hloc', hwlt, hlatest, hnodrain, hnocrash, hnoR, hnodTo2⟩ := hnew
    have hri : run[i]? = some (.drainDev l) := run_drain_of hi
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    obtain ⟨c2, v2, E2, hrw, hh2, hl2, hc2, hk2, ho2⟩ := run_devWrite_of hev'
    have hlatest' : ∀ k, w < k → k < i → ∀ c v e, run[k]? = some (.devWrite c v e) →
        e.loc ≠ l ∨ ∃ k', k < k' ∧ k' < i ∧ (run[k']? = some (.drainDev l) ∨ run[k']? = some .crash ∨
          (∃ d, run[k']? = some (.resetDev d)) ∨ ∃ c' val', run[k']? = some (.drainDevTo c' v e val') ∧ identAlive (fun k => (run[k]?).bind Step.evOf) l (toHandle v) e k (k' + 1) = false) := by
      intro k hk1 hk2 c v e hk3
      have hklen : k < run.length := (List.getElem?_eq_some_iff.mp hk3).1
      have hms := allSteps_at hR.guar.memorySafe hklen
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
      have h1 : (readRun (State.empty dom dR) [] run)[w]? =
          some (.devWrite (toHandle v2) E2) := by
        rw [reading_at_step hrw]
        simp only [readStep]
      have h2 : (readX dom dR ua run).event w = some (.devWrite (toHandle v2) E2) := h1
      rw [hev'] at h2
      have hpair := Option.some.inj h2
      injection hpair with hh1 he1
      exact ⟨hh1, he1⟩
    have hnoTo' : ∀ k, w < k → k < i → ∀ (c' : Ctx) (v' : Cap) (e' : Event) (val' : Nat),
        run[k]? ≠ some (.drainDevTo c' v' e' val') ∨ ¬(v' = v2 ∧ e' = E2) ∨
        identAlive (fun k => (run[k]?).bind Step.evOf) E2.loc (toHandle v2) E2 w (k + 1) = true := by
      intro k hk1 hk2 c' v' e'' val'
      by_cases hnm : v' = v2 ∧ e'' = E2
      · refine Or.inr (Or.inr ?_)
        have hal : identAlive (readX dom dR ua run).event l h' e' w (k + 1) = true :=
          identAlive_antitone (by omega) (by omega) hnodTo2
        unfold identAlive at hal ⊢
        rw [← hh'.1, ← hh'.2, hloc', identState_evOf_readX]
        exact hal
      · exact Or.inr (Or.inl hnm)
    have hpend : ((State.empty dom dR).after (run.take i)).devPending.find?
        (fun p => p.2.2.loc = l) = some (c2, v2, E2) :=
      devPending_find_of_devWrite hR hrw (hl2.symm.trans hloc') hwlt
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hri).1)
        (fun k hk1 hk2 => ⟨fun hk3 => hnodrain k hk1 hk2 (ev_of_run hk3),
          fun hk3 => hnocrash k hk1 hk2 (ev_of_run hk3)⟩)
        (fun k hk1 hk2 d hk3 => hnoR k hk1 hk2 d (ev_of_run hk3)) hlatest' hnoTo'
    have hf := allSteps_at (hR.guar.faithful hR.coh) (List.getElem?_eq_some_iff.mp hrw).1
    rw [Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hrw).1).symm.trans hrw)] at hf
    rw [hc2, show E2.ctx = c2 from hf.1] at hnt
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR ua run).Covers (toHandle via) l := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase]; exact h1
      · rw [show (toHandle via).base = h.base from hbase]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl l).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨l, c2, v2, E2, c, via, hri, hrj,
        ⟨w, hwlt, hrw, devWrite_started hR hrw (hc2 ▸ hst)⟩, fun ht => hnt (takenOver_read ht), hpend,
        hl2.symm.trans hloc', by rw [hbase]; exact h1,
        by rw [hcell]; exact hr2,
        fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))))))))))
  · intro i j h' e' v w c h hi hj hp hst hnt hl
    obtain ⟨hev', hw'w, -, hwlt, hint⟩ := hp
    obtain ⟨via, hrj, hvia⟩ := run_erase_of hj
    obtain ⟨hk, hs⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
    obtain ⟨c2, v2, E2, val, hri', hh2, hh1⟩ : ∃ c2 v2 E2 val,
        run[i] = .drainDevTo c2 v2 E2 val ∧ E2 = e' ∧ toHandle v2 = h' := by
      cases hst : run[i] with
      | drainDevTo c2 v2 E2 val =>
        rw [hst] at hs
        dsimp only [readStep] at hs
        injection hs with h1 h2 h3
        exact ⟨c2, v2, E2, val, rfl, h2.symm, h1.symm⟩
      | _ =>
        rw [hst] at hs
        simp only [readStep, ↓reduceCtorEq] at hs
    have hri : run[i]? = some (.drainDevTo c2 v2 E2 val) := by
      rw [List.getElem?_eq_getElem hk, hri']
    have hms := allSteps_at hR.guar.memorySafe hk
    rw [hri'] at hms
    have hpost : ProgramPost (State.empty dom dR) run i c2 v2 E2 ∧ ¬ TakenOver run c2 j := by
      obtain ⟨c3, v3, hrw, hv3⟩ := run_devWrite_cap_of hev'
      have hc3 : e'.ctx = c3 := by
        have hwl := (List.getElem?_eq_some_iff.mp hrw).1
        have hf := allSteps_at (hR.guar.faithful hR.coh) hwl
        rw [Option.some.inj ((List.getElem?_eq_getElem hwl).symm.trans hrw)] at hf
        exact hf.1
      have hc : c3 = c2 := by
        rw [← hc3, ← hh2]
        exact devPending_ctx_take hR.fit i (Nat.le_of_lt hk) _ hms.1
      have hvv : v3 = v2 :=
        congrArg (fun h : Handle => (⟨h.base, h.gen, h.write⟩ : Cap)) (hv3.trans hh1.symm)
      rw [hc, hvv, ← hh2] at hrw
      refine ⟨⟨w, hwlt, hrw, devWrite_started (ua := ua) hR hrw ?_⟩, fun ht => hnt (takenOver_read ?_)⟩
      · rw [hh2]
        exact hst
      · rw [hc3, hc]
        exact ht
    obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
    have hbase : via.loc = h.base := congrArg Handle.base hvia
    have hgen : via.gen = h.gen := congrArg Handle.gen hvia
    have hcov : (readX dom dR ua run).Covers (toHandle via) E2.loc := by
      refine ⟨a, size, o, lb, kd, pu, ?_, ?_, ?_⟩
      · rw [show (toHandle via).base = h.base from hbase, show (toHandle via).gen = h.gen from hgen]; exact hcr
      · rw [show (toHandle via).base = h.base from hbase, hh2]; exact h1
      · rw [show (toHandle via).base = h.base from hbase, hh2]; exact h2
    obtain ⟨cell, hcell, hr1, hr2⟩ := (cover_iff hR hrj rfl E2.loc).mpr hcov
    exact Classical.byContradiction fun hno => hR.guar.raceFree.1 i j (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c2, v2, E2, val, c, via, hri, hrj, hpost.1, hpost.2, hms.1,
      by rw [hbase, hh2]; exact h1,
      by rw [hcell]; exact hr2,
      fun hs => hno (Or.inl (stepHb_read hR hs)), fun hs => hno (Or.inr (stepHb_read hR hs))⟩))))))))))))))))

end Gabbro.Core.AB
