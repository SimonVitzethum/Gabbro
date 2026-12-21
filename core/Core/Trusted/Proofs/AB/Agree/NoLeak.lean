module

public import Core.Trusted.Proofs.AB.NoLeakParts
public import Core.Trusted.Proofs.AB.NoLeakCell

/-
  A and B agree on leak freedom. A handle B finds a context holding at its end is in A's list of the
  context's handles; its cell was created, and after its creation it is either still live in A's state or
  some step ended it. Every earlier end of the cell is ordered before the end of the context by A's race
  freedom, for every creator; and for a cell a started context created, A forbids a live cell among the
  handles at the end, so a step ended it before.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- When a context of the reading of a run of A ends or leaves its domain, every cell whose handle it
holds has ended before, and its locks and tickets are settled before it, as at its end. -/
theorem agree_noLeak {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    NoLeak (readX dom dR run) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp he hh
    have hri : run[i]? = some (.endCtx c shp) := by
      obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[i] = st
      intro hs
      cases st <;> cases hs
      rfl
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hnend : ((State.empty dom dR).after (run.take i)).ended c = false := by
      have ho := allSteps_at hR.origin hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at ho
      rcases ho with ⟨c0, _, hend, _, hc0, _⟩ | ho | ⟨hT, _⟩
      · have hcc : c = c0 := hc0
        rw [hcc]
        exact hend
      · exact (ho : False).elim
      · cases hT
    have hri' : run[i] = .endCtx c shp := by
      have hh' := hri
      rw [List.getElem?_eq_getElem hil] at hh'
      exact Option.some.inj hh'
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    exact ⟨noLeak_cell_order hR he rfl rfl hri hnend
        (fun f cap e hcap he2 hl hg hf => hR.guar.raceFree.2.1 i f c cap e shp hri hcap he2 hl hg hf) h hh,
      fun hprog => noLeak_cell hR he rfl rfl hri hnend hleak.1
        (fun f cap e hcap he2 hl hg hf => hR.guar.raceFree.2.1 i f c cap e shp hri hcap he2 hl hg hf)
        h hh hprog⟩
  · intro i c l r shp hev
    have hri : run[i]? = some (.endCtx c shp) := by
      obtain ⟨hk, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[i] = st
      intro hs
      cases st <;> cases hs
      rfl
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hri' : run[i] = .endCtx c shp := by
      have hh := hri
      rw [List.getElem?_eq_getElem hil] at hh
      exact Option.some.inj hh
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    exact noLeak_locks hR hri rfl rfl hleak.2.1 hleak.2.2 l r
  · intro i c d h shp he hh
    have hri : run[i]? = some (.switchDomain c d shp) := by
      obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[i] = st
      intro hs
      cases st <;> cases hs
      rfl
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hnend : ((State.empty dom dR).after (run.take i)).ended c = false := by
      have ho := allSteps_at hR.origin hil
      rw [List.getElem?_eq_getElem hil] at hri
      rw [Option.some.inj hri] at ho
      rcases ho with ⟨c0, _, hend, _, hc0, _⟩ | ho | ⟨hT, _⟩
      · have hcc : c = c0 := hc0
        rw [hcc]
        exact hend
      · exact (ho : False).elim
      · cases hT
    have hri' : run[i] = .switchDomain c d shp := by
      have hh' := hri
      rw [List.getElem?_eq_getElem hil] at hh'
      exact Option.some.inj hh'
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    exact ⟨noLeak_cell_order hR he rfl rfl hri hnend
        (fun f cap e hcap he2 hl hg hf => hR.guar.raceFree.2.2.2.2.1 i f c d cap e shp hri hcap he2 hl hg hf) h hh,
      fun hprog => noLeak_cell hR he rfl rfl hri hnend hleak.1
        (fun f cap e hcap he2 hl hg hf => hR.guar.raceFree.2.2.2.2.1 i f c d cap e shp hri hcap he2 hl hg hf)
        h hh hprog⟩
  · intro i c d l r shp hev
    have hri : run[i]? = some (.switchDomain c d shp) := by
      obtain ⟨hk, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hs
      generalize run[i] = st
      intro hs
      cases st <;> cases hs
      rfl
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hri' : run[i] = .switchDomain c d shp := by
      have hh := hri
      rw [List.getElem?_eq_getElem hil] at hh
      exact Option.some.inj hh
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    exact noLeak_locks hR hri rfl rfl hleak.2.1 hleak.2.2 l r
  · intro i c₀ c hs l r shp hev
    have hri : run[i]? = some (.preempt c₀ c shp) := by
      obtain ⟨hk, hst⟩ := reading_at (hev : (readRun (State.empty dom dR) [] run)[i]? = _)
      rw [List.getElem?_eq_getElem hk]
      revert hst
      generalize run[i] = st
      intro hst
      cases st with
      | preempt a b =>
        cases hst
        rfl
      | _ => cases hst
    have hil : i < run.length := (List.getElem?_eq_some_iff.mp hri).1
    have hri' : run[i] = .preempt c₀ c shp := by
      have hh := hri
      rw [List.getElem?_eq_getElem hil] at hh
      exact Option.some.inj hh
    have hleak := allSteps_at hR.guar.leakFree hil
    rw [hri'] at hleak
    simp only [leakFreeAt] at hleak
    have hss : ∀ {k : Nat} {r : Step}, run[k]? = some r →
        ((readRun (State.empty dom dR) [] run)[k]?).isSome = true :=
      fun {k r} h => by rw [reading_at_step h]; exact rfl
    have hb_preempt : ∀ {t : Nat} {st : Step}, t < i → run[t]? = some st → st.ctx = c → st.ofHw = false →
        (∀ k, t < k → k < i → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) → Hb (readX dom dR run) t i := by
      intro t st ht hst hctx hof hnc
      exact stepHb_read hR (StepHb.sync ⟨ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c₀, c, st, _, hri, hst, Or.inl ⟨hctx, hof⟩, hnc⟩)))))))))⟩)
    refine ⟨fun a ha hai => ?_, fun w hw hwi => ?_⟩
    · by_cases hcr : (readX dom dR run).CrashBetween a i
      · exact Or.inl hcr
      · right
        by_contra hno
        push_neg at hno
        have hai' : a < i := hR.hb _ _ hai
        have hacq : run[a]? = some (.lockAcquire c l r) := run_acquire_of ha
        have hnc : ∀ t, a < t → t < i → run[t]? ≠ some .crash ∧ run[t]? ≠ some .crashWarm := by
          intro t ht1 ht2
          constructor
          · intro htc
            apply hcr
            have hkB : (readX dom dR run).event t = some .crash :=
              (crash_reading (dR := dR) (dom := dom)).mp htc
            exact ⟨t, Or.inl hkB, hb_to_crash ht1 (hss hacq) hkB, hb_from_crash ht2 hkB (hss hri)⟩
          · intro htc
            apply hcr
            have hkB : (readX dom dR run).event t = some .crashWarm :=
              (crashWarm_reading (dR := dR) (dom := dom)).mp htc
            exact ⟨t, Or.inr hkB, hb_to_crashWarm ht1 (hss hacq) hkB, hb_from_crashWarm ht2 hkB (hss hri)⟩
        have hnrel : ∀ t, a < t → t < i → run[t]? ≠ some (.lockRelease c l) := by
          intro t ht1 ht2 htr
          have htB : (readX dom dR run).event t = some (.lockRelease c l) := ev_of_run htr
          have hb1 : Hb (readX dom dR run) a t :=
            stepHb_read hR (StepHb.po ht1 hacq htr rfl rfl rfl)
          have hb2 : Hb (readX dom dR run) t i := hb_preempt ht2 htr rfl rfl (fun k hk1 hk2 =>
            hnc k (Nat.lt_trans ht1 hk1) hk2)
          exact hno t hb1 hb2 htB
        exact hleak.1 l r (held_forward hR.guar.lockDiscipline (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hacq hai' (Nat.le_of_lt hil) hnc hnrel)
    · by_cases hcrw : (readX dom dR run).CrashBetween w i
      · exact Or.inl hcrw
      · have hwi' : w < i := hR.hb _ _ hwi
        have hrw : run[w]? = some (.lockWait c l) := by
          obtain ⟨hk, hs⟩ := reading_at (hw : (readRun (State.empty dom dR) [] run)[w]? = _)
          rw [List.getElem?_eq_getElem hk]
          revert hs
          generalize run[w] = st
          intro hs
          cases st <;> cases hs
          rfl
        obtain ⟨k, hk1, hk2, hk3⟩ := ticket_none_between dom run c l (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) (hleak.2 l) w hwi' hrw
        rcases hk3 with hcrash | hcrash | ⟨rk, hacq⟩
        · exact Or.inl ⟨k, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
            hb_to_crash hk1 (hss hrw) ((crash_reading (dR := dR) (dom := dom)).mp hcrash),
            hb_from_crash hk2 ((crash_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
        · exact Or.inl ⟨k, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hcrash),
            hb_to_crashWarm hk1 (hss hrw) ((crashWarm_reading (dR := dR) (dom := dom)).mp hcrash),
            hb_from_crashWarm hk2 ((crashWarm_reading (dR := dR) (dom := dom)).mp hcrash) (hss hri)⟩
        · refine Or.inr ⟨k, rk, ev_of_run hacq, stepHb_read hR (StepHb.po hk1 hrw hacq rfl rfl rfl), ?_⟩
          exact hb_preempt hk2 hacq rfl rfl (fun kk hkk1 hkk2 => ⟨fun hkc => by
            apply hcrw
            have hkB : (readX dom dR run).event kk = some .crash :=
              (crash_reading (dR := dR) (dom := dom)).mp hkc
            exact ⟨kk, Or.inl hkB, hb_to_crash (Nat.lt_trans hk1 hkk1) (hss hrw) hkB,
              hb_from_crash hkk2 hkB (hss hri)⟩,
            fun hkc => by
            apply hcrw
            have hkB : (readX dom dR run).event kk = some .crashWarm :=
              (crashWarm_reading (dR := dR) (dom := dom)).mp hkc
            exact ⟨kk, Or.inr hkB, hb_to_crashWarm (Nat.lt_trans hk1 hkk1) (hss hrw) hkB,
              hb_from_crashWarm hkk2 hkB (hss hri)⟩⟩)

end Gabbro.Core.AB

