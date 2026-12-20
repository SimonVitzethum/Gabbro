module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.Resid.ResidStep
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Race
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Disjoint

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- A reachable classified non-switch step is in canonical classified form:
    the two extra predicates agree away from domain switches. -/
theorem pBigFormXR_to_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormXR h s r)
    (hsw : ∀ c d, r ≠ .switchDomain c d) : PBigFormX h s r := by
  refine ⟨hf.1, ?_, hf.2.2⟩
  cases r with
  | switchDomain c d => exact absurd rfl (hsw c d)
  | _ => exact hf.2.1

/-- Cells-ok preservation along a reachable classified step: a domain
    switch does not touch cells, and every other step is canonical. -/
theorem pBigCellsOk_apply_formXR {h : Hw} {s : State} {r : Step} (hok : PBigCellsOk s)
    (hf : PBigFormXR h s r) : PBigCellsOk (r.apply s) := by
  cases r with
  | switchDomain c d => exact hok
  | _ => exact pBigCellsOk_apply_formX hok (pBigFormXR_to_formX hf (by intro c d hcon; cases hcon))

/-- The domain-switch facts of a reachable classified step, from its form
    component alone. -/
theorem pBig_switch_formXR {h : Hw} {s : State} {c : Ctx} {d : Domain}
    (hf : PBigFormXR h s (.switchDomain c d)) :
    (c = 0 ∧ d = 1 ∧ s.dom 0 = 0) ∨ (c = 0 ∧ d = 0 ∧ s.dom 0 = 1) := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
      ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq | ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size', label', kind', purpose', dd'', layout', exec', heq, -⟩ | ⟨cap', dd'', shp, heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest'', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq | ⟨heq, hdom⟩ | ⟨heq, hdom⟩ |
      heq | ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ | ⟨m', heq, -⟩ | heq <;>
    cases heq <;>
    first
      | exact Or.inl ⟨rfl, rfl, hdom⟩
      | exact Or.inr ⟨rfl, rfl, hdom⟩

/-- Race freedom of a `p_big` run from a free start. -/
theorem pBig_raceFree_of_reachesR {M : CodeModel} {h : Hw}
    (hclass : PBigStepClassR (M := M) h) (hE : M.elaborate = elaborateText)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) u0 es u)
    (hrun : PBigRunOk u0.ref (emitted CEv.emit es)) :
    RaceFree u0.ref (emitted CEv.emit es) := by
  have hinv0 : PBigInvR u0 := hu0
  have hstep : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st →
      (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
      PBigFormXR h ((u0.ref).after ((emitted CEv.emit es).take k)) st := by
    intro k st hk
    have hres := pBig_run_stepR hclass hinv0 hr hk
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
        ⟨ri, l, c', ee, hi, hri, hj, -, -, hnhb1, hnhb2⟩)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc1, -, -, -, -, -⟩ := pBig_access_formX (pBigFormXR_to_formX hfi (by intro c' d' hcon; cases hcon))
        subst hc1
        rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
        · cases heq
        · cases heq
        · obtain ⟨hc2, -, -, -, -, -⟩ := pBig_access_formX (pBigFormXR_to_formX hfj (by intro c' d' hcon; cases hcon))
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
            · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hfj
              (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hj)) hj
              rcases pBig_formX_capUsed (pBigFormXR_to_formX hfi
                (by intro c' d' hcon; subst hcon; simp only [Step.capUsed, reduceCtorEq] at hi)) hi with ⟨hctxi, hofi⟩ | hctxi
              · exact hnhb (pBig_hb_po hij hri hrj (hctxi.trans hcap.1.symm) hofi hcap.2)
              · have hijne : i ≠ j := by omega
                have hraw : PBigRaceRaw (u0.ref) (emitted CEv.emit es) i j :=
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
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_wrap_formX (pBigFormXR_to_formX hfi (by intro c' d' hcon; cases hcon))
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
          · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hfj
            (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hj)) hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_access_formX (pBigFormXR_to_formX hfi (by intro c' d' hcon; cases hcon))
        subst hc
        rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
        · cases heq
        · cases heq
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX (pBigFormXR_to_formX hfj (by intro c' d' hcon; cases hcon))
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
      · obtain ⟨hc2, -, -, -, -, -⟩ := pBig_access_formX (pBigFormXR_to_formX hfj (by intro c' d' hcon; cases hcon))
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
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_ctEq_formX (pBigFormXR_to_formX hfi (by intro c' d' hcon; cases hcon))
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
          · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hfj
            (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hj)) hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
      · cases heq
      · cases heq
      · obtain ⟨hc, -, -, -, -, -, -, -⟩ := pBig_crypto_formX (pBigFormXR_to_formX hfi
        (by intro c' d' hcon; cases hcon))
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
          · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hfj
            (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hj)) hj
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
      · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX (pBigFormXR_to_formX hfj (by intro c' d' hcon; cases hcon))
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
  · intro i f c cap e hi _ hfbind _ _ hfilt
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · have hc0 : c = 0 := pBig_formX_endCtx_ctx (pBigFormXR_to_formX hfi (by intro c' d' hcon; cases hcon))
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
        · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hff
          (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hfbind)) hfbind
          exact pBig_hb_po hfilt hrf hi hcap.1 hcap.2 rfl
  · intro i c d' z cz e hi hz hlt _
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · rcases pBig_switch_formXR hfi with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> subst hc
      · rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
        · cases heq
        · cases heq
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX (pBigFormXR_to_formX hfz (by intro c' d' hcon; cases hcon))
          subst hc'
          exact pBig_hb_po hlt hz hi rfl rfl rfl
      · rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
        · cases heq
        · cases heq
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX (pBigFormXR_to_formX hfz (by intro c' d' hcon; cases hcon))
          subst hc'
          exact pBig_hb_po hlt hz hi rfl rfl rfl
  · intro w z c v ev a d cz e hw _ hz hlt _ _ _
    rcases hstep hw with ⟨d0, rd, heq⟩ | ⟨cell0, w0, heq⟩ | hfw
    · cases heq
    · cases heq
    · obtain ⟨hc, -, -, -, -, -⟩ := pBig_access_formX (pBigFormXR_to_formX hfw (by intro c' d' hcon; cases hcon))
      subst hc
      rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
      · cases heq
      · cases heq
      · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX (pBigFormXR_to_formX hfz (by intro c' d' hcon; cases hcon))
        subst hc'
        exact pBig_hb_po hlt hw hz rfl rfl rfl
  · intro i f c d' cap e hi _ hfbind _ _ hfilt
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · rcases pBig_switch_formXR hfi with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> subst hc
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
          · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hff
            (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hfbind)) hfbind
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
          · have hcap := pBig_formX_capEnded (pBigFormXR_to_formX hff
            (by intro c' d' hcon; subst hcon; simp only [Step.capEnded, reduceCtorEq] at hfbind)) hfbind
            exact pBig_hb_po hfilt hrf hi hcap.1 hcap.2 rfl

/-- The mark-before-requirement order of a `p_big` run from a free start. -/
theorem pBig_requiredOrdered_of_reachesR {M : CodeModel} {h : Hw}
    (hclass : PBigStepClassR (M := M) h) (hE : M.elaborate = elaborateText)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) u0 es u)
    (hrun : PBigRunOk u0.ref (emitted CEv.emit es)) :
    RequiredOrdered (emitted CEv.emit es) := by
  have hinv0 : PBigInvR u0 := hu0
  have hstep : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st →
      (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
      PBigFormXR h ((u0.ref).after ((emitted CEv.emit es).take k)) st := by
    intro k st hk
    have hres := pBig_run_stepR hclass hinv0 hr hk
    exact hres
  intro i c p hi
  obtain ⟨j, c', hjmark, hjlt, hcrash⟩ := hrun.2.2.2.2.1 i c p hi
  rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
  · cases heq
  · cases heq
  · obtain ⟨hc, hp⟩ := pBig_formX_require_ctx (pBigFormXR_to_formX hfi (by intro c' d' hcon; cases hcon))
    subst hc
    subst hp
    rcases hstep hjmark with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfm
    · cases heq
    · cases heq
    · obtain ⟨hc', hp'⟩ := pBig_formX_mark_ctx (pBigFormXR_to_formX hfm (by intro c' d' hcon; cases hcon))
      subst hc'
      exact ⟨j, 0, hjmark, pBig_hb_po hjlt hjmark hi rfl rfl rfl, hcrash⟩


/-- An admissible start state has disjoint bounded cells: it has no cell. -/
theorem pBigCellsOk_of_invR {u : CSys} (hu : PBigInvR u) : PBigCellsOk u.ref := by
  refine ⟨?_, hu.inv.disjoint⟩
  intro b cell hb
  exact ⟨(hu.inv.cells b cell hb).1.1, (hu.inv.cells b cell hb).2.2.2.2.1⟩

/-- Disjointness of a `p_big` run from a free start. -/
theorem pBig_disjointRunR {M : CodeModel} {h : Hw}
    (hclass : PBigStepClassR (M := M) h) (hE : M.elaborate = elaborateText)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) u0 es u) :
    DisjointRun u0.ref (emitted CEv.emit es) := by
  have hinv0 : PBigInvR u0 := hu0
  obtain ⟨-, hall⟩ := pBig_allSteps_reachesR hclass
    (P := fun s r => PBigCellsOk s → PBigCellsOk (r.apply s))
    (fun hf hok => pBigCellsOk_apply_formXR hok hf) hinv0 hr
  have hinit : PBigCellsOk u0.ref := pBigCellsOk_of_invR hu0
  have key : ∀ n, n ≤ (emitted CEv.emit es).length →
      PBigCellsOk (u0.ref.after ((emitted CEv.emit es).take n)) :=
    fun n hn => pBigCellsOk_after_take hall hinit n hn
  exact ⟨fun n hn b cell hb => (key n hn).1 b cell hb,
    fun n hn b b' cell cell' hb hb' hne h1 h2 =>
      (key n hn).2 b b' cell cell' hb hb' hne h1 h2⟩

end Gabbro.Core.Goal.M1
