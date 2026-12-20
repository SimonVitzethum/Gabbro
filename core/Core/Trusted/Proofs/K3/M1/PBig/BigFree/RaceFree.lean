module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.TransferFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Race

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Race freedom and the mark order of a `p_big` run from a free start: the
  canonical proofs of 'Big5/Race.lean' with the free step classification and
  the free initial invariant in place of the canonical ones; the run
  hypothesis is `PBigRunOk` at the free start state.
-/

/-- Race freedom of a `p_big` run from a free start. -/
theorem pBig_raceFree_of_reaches_free {M : CodeModel} {h : Hw}
    (hclass : PBigStepClassFree (M := M) h) (hE : M.elaborate = elaborateText)
    {sInit : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart sInit)
    (hdom : sInit.dom = M.initDom p_big) (hdurr : sInit.durRegion = durableOfText p_big)
    (hctl : AdmissibleCtl (M.code p_big) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) ⟨sInit, ctl, fun _ => 0, []⟩ es u)
    (hrun : PBigRunOk sInit (emitted CEv.emit es)) :
    RaceFree sInit (emitted CEv.emit es) := by
  have hinv0 : PBigInvFree ⟨sInit, ctl, fun _ => 0, []⟩ :=
    pBigInvFree_init hE hs hdom hdurr hctl
  have hstep : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st →
      (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
      PBigFormX h ((sInit).after ((emitted CEv.emit es).take k)) st := by
    intro k st hk
    have hres := pBig_run_step_free hclass hinv0 hr hk
    exact hres
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hrace
    rcases hrace with
      (⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, hconf, -, hnhb1, hnhb2⟩ |
        ⟨uu, ee, hi, hj, hloc, hgen, hij, hnhb⟩ |
        ⟨c, key, dest, ee, hi, hj, hloc, hij, hnhb⟩ |
        ⟨c, v, ev, a, d, c', ee, hi, hj, -, -, hnhb1, hnhb2⟩ |
        ⟨ri, l, c2, v2, e2, a2, d2, hi, hri, hj, -, -, hnhb1, hnhb2⟩ |
        ⟨ri, rj, l, hi, hj, hwi, hrj, hne, hnhb1, hnhb2⟩ |
        ⟨c, a, b, d, ee, hi, hj, -, hij, hnhb⟩ |
        ⟨c, key, n, p, al, d, ee, hi, hj, -, hij, hnhb⟩ |
        ⟨ri, l, c', ee, hi, hri, hj, -, -, hnhb1, hnhb2⟩ |
        ⟨c10, v10, ev10, a10, d10, l10, cw, vw, ew, hi, hj, hloc, hne, hfind, hewloc, -, -⟩ |
        ⟨l11, cw, vw, ew, c11, v11, ev11, a11, d11, hi, hj, hloc, hne, hfind, hewloc, -, -⟩ |
        ⟨c12, v12, ev12, c12', e12, hi, hj, hloc12, hgen12, -, -⟩ |
        ⟨l13, cw, vw, ew, c13, e13, hi, hj, hfind, hewloc, hloc13, hsize13, -, -⟩)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc1, -, -, -, -, -⟩ := pBig_access_formX hfi
        subst hc1
        rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
        · cases heq
        · cases heq
        · obtain ⟨hc2, -, -, -, -, -⟩ := pBig_access_formX hfj
          subst hc2
          exact hconf.2.1 (hfi.2.1.2.2.1.trans hfj.2.1.2.2.1.symm)
    · cases hri : (emitted CEv.emit es)[i]? with
      | none =>
        rw [hri] at hi
        cases hi
      | some sti =>
        rw [hri] at hi
        simp only [Option.bind_some] at hi
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hri with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
          · cases hi
          · cases hi
          · rcases hstep hrj with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfj
            · cases hj
            · cases hj
            · have hcap := pBig_formX_capEnded hfj hj
              rcases pBig_formX_capUsed hfi hi with ⟨hctxi, hofi⟩ | hctxi
              · exact hnhb (pBig_hb_po hij hri hrj (hctxi.trans hcap.1.symm) hofi hcap.2)
              · have hijne : i ≠ j := by omega
                have hraw : PBigRaceRaw (sInit) (emitted CEv.emit es) i j :=
                  Or.inr (Or.inl ⟨uu, ee, by rw [hri]; exact hi, by rw [hrj]; exact hj,
                    hloc, hgen, hij⟩)
                obtain ⟨k, hkbet, hkcrash⟩ := hrun.1 i j hijne
                  (Or.inl ⟨sti, hri, hctxi⟩) hraw
                rcases hkbet with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
                · exact hnhb (pBig_hb_crash_between hik hkj hkcrash hri hrj)
                · omega
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_wrap_formX hfi
        subst hc
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hrj with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfj
          · cases hj
          · cases hj
          · have hcap := pBig_formX_capEnded hfj hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_access_formX hfi
        subst hc
        rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
        · cases heq
        · cases heq
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfj
          subst hc'
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact hnhb1 (pBig_hb_po hlt hi hj rfl rfl rfl)
          · subst heq
            rw [hi] at hj
            cases hj
          · exact hnhb2 (pBig_hb_po hgt hj hi rfl rfl rfl)
    · have hctxi : ri.ctx = 0 ∧ ri.ofHw = false := by
        rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfi.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
            cases heq <;>
            first
              | exact ⟨rfl, rfl⟩
              | (rcases hri with hrr | hrr <;> cases hrr)
      have hijne : i ≠ j := by
        intro heq
        subst heq
        have hstep_eq : ri = .access c2 v2 e2 a2 d2 := Option.some.inj (hi.symm.trans hj)
        subst hstep_eq
        rcases hri with hrr | hrr <;> cases hrr
      rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
      · cases heq
      · cases heq
      · obtain ⟨hc2, -, -, -, -, -⟩ := pBig_access_formX hfj
        subst hc2
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact hnhb1 (pBig_hb_po hlt hi hj hctxi.1 hctxi.2 rfl)
        · exact absurd heq hijne
        · exact hnhb2 (pBig_hb_po hgt hj hi hctxi.1.symm rfl hctxi.2)
    · have hctxi : ri.ctx = 0 ∧ ri.ofHw = false := by
        rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfi.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
            cases heq <;>
            first
              | exact ⟨rfl, rfl⟩
              | cases hwi
      have hctxj : rj.ctx = 0 ∧ rj.ofHw = false := by
        rcases hstep hj with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfj
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfj.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
            cases heq <;>
            first
              | exact ⟨rfl, rfl⟩
              | (rcases hrj with hrr | hrr <;> cases hrr)
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hnhb1 (pBig_hb_po hlt hi hj (hctxi.1.trans hctxj.1.symm) hctxi.2 hctxj.2)
      · exact absurd heq hne
      · exact hnhb2 (pBig_hb_po hgt hj hi (hctxj.1.trans hctxi.1.symm) hctxj.2 hctxi.2)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_ctEq_formX hfi
        subst hc
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hrj with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfj
          · cases hj
          · cases hj
          · have hcap := pBig_formX_capEnded hfj hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc, -, -, -, -, -, -, -⟩ := pBig_crypto_formX hfi
        subst hc
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hrj with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfj
          · cases hj
          · cases hj
          · have hcap := pBig_formX_capEnded hfj hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · have hctxi : ri.ctx = 0 ∧ ri.ofHw = false := by
        rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfi.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
            cases heq <;>
            first
              | exact ⟨rfl, rfl⟩
              | (rcases hri with hrr | hrr <;> cases hrr)
      rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
      · cases heq
      · cases heq
      · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfj
        subst hc'
        have hijne : i ≠ j := by
          intro heq
          subst heq
          have hstep_eq : ri = .erase 0 ee := Option.some.inj (hi.symm.trans hj)
          subst hstep_eq
          rcases hri with hrr | hrr <;> cases hrr
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact hnhb1 (pBig_hb_po hlt hi hj hctxi.1 hctxi.2 rfl)
        · exact absurd heq hijne
        · exact hnhb2 (pBig_hb_po hgt hj hi hctxi.1.symm rfl hctxi.2)
    · rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
      · cases heq
      · cases heq
      · rcases hfj.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq         cases heq
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · rcases hfi.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq         cases heq
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · rcases hfi.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq         cases heq
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · rcases hfi.1 with ⟨c', dd', rd', heq, hc⟩ | ⟨c', cell', w', heq, hc⟩ | ⟨c', pc, n, cell', w', sc, ds, heq,
          hc⟩ |
            ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
            ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
            ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
            ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
            ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
            ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
            ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq |
            ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq         cases heq
  · intro i f c cap e hi _ hfbind _ _ hfilt
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · have hc0 : c = 0 := pBig_formX_endCtx_ctx hfi
      subst hc0
      cases hrf : (emitted CEv.emit es)[f]? with
      | none =>
        rw [hrf] at hfbind
        cases hfbind
      | some stf =>
        rw [hrf] at hfbind
        simp only [Option.bind_some] at hfbind
        rcases hstep hrf with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hff
        · cases hfbind
        · cases hfbind
        · have hcap := pBig_formX_capEnded hff hfbind
          exact pBig_hb_po hfilt hrf hi hcap.1 hcap.2 rfl
  · intro i c d' z cz e hi hz hlt _
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · rcases pBig_switch_formX hfi with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> subst hc
      · rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
        · cases heq
        · cases heq
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfz
          subst hc'
          exact pBig_hb_po hlt hz hi rfl rfl rfl
      · rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
        · cases heq
        · cases heq
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfz
          subst hc'
          exact pBig_hb_po hlt hz hi rfl rfl rfl
  · intro w z c v ev a d cz e hw _ hz hlt _ _ _
    rcases hstep hw with ⟨d0, rd, heq⟩ | ⟨cell0, w0, heq⟩ | hfw
    · cases heq
    · cases heq
    · obtain ⟨hc, -, -, -, -, -⟩ := pBig_access_formX hfw
      subst hc
      rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
      · cases heq
      · cases heq
      · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfz
        subst hc'
        exact pBig_hb_po hlt hw hz rfl rfl rfl
  · intro i f c d' cap e hi _ hfbind _ _ hfilt
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · rcases pBig_switch_formX hfi with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> subst hc
      · cases hrf : (emitted CEv.emit es)[f]? with
        | none =>
          rw [hrf] at hfbind
          cases hfbind
        | some stf =>
          rw [hrf] at hfbind
          simp only [Option.bind_some] at hfbind
          rcases hstep hrf with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hff
          · cases hfbind
          · cases hfbind
          · have hcap := pBig_formX_capEnded hff hfbind
            exact pBig_hb_po hfilt hrf hi hcap.1 hcap.2 rfl
      · cases hrf : (emitted CEv.emit es)[f]? with
        | none =>
          rw [hrf] at hfbind
          cases hfbind
        | some stf =>
          rw [hrf] at hfbind
          simp only [Option.bind_some] at hfbind
          rcases hstep hrf with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hff
          · cases hfbind
          · cases hfbind
          · have hcap := pBig_formX_capEnded hff hfbind
            exact pBig_hb_po hfilt hrf hi hcap.1 hcap.2 rfl

/-- The mark-before-requirement order of a `p_big` run from a free start. -/
theorem pBig_requiredOrdered_of_reaches_free {M : CodeModel} {h : Hw}
    (hclass : PBigStepClassFree (M := M) h) (hE : M.elaborate = elaborateText)
    {sInit : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart sInit)
    (hdom : sInit.dom = M.initDom p_big) (hdurr : sInit.durRegion = durableOfText p_big)
    (hctl : AdmissibleCtl (M.code p_big) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) ⟨sInit, ctl, fun _ => 0, []⟩ es u)
    (hrun : PBigRunOk sInit (emitted CEv.emit es)) :
    RequiredOrdered (emitted CEv.emit es) := by
  have hinv0 : PBigInvFree ⟨sInit, ctl, fun _ => 0, []⟩ :=
    pBigInvFree_init hE hs hdom hdurr hctl
  have hstep : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st →
      (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
      PBigFormX h ((sInit).after ((emitted CEv.emit es).take k)) st := by
    intro k st hk
    have hres := pBig_run_step_free hclass hinv0 hr hk
    exact hres
  intro i c p hi
  obtain ⟨j, c', hjmark, hjlt, hcrash⟩ := hrun.2.2.2.2.1 i c p hi
  rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
  · cases heq
  · cases heq
  · obtain ⟨hc, hp⟩ := pBig_formX_require_ctx hfi
    subst hc
    subst hp
    rcases hstep hjmark with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfm
    · cases heq
    · cases heq
    · obtain ⟨hc', hp'⟩ := pBig_formX_mark_ctx hfm
      subst hc'
      exact ⟨j, 0, hjmark, pBig_hb_po hjlt hjmark hi rfl rfl rfl, hcrash⟩

end Gabbro.Core.Goal.M1
