module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Disjoint
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Race freedom and the mark order of a `p_big` run (assignment K3-BA2): from the
  escape-free classification (every emitted step is a tick or touch of context `0`
  or a classified step at the state before it) and the run hypothesis `PBigRunOk`.
-/


/-- A classified step is performed by context `0` or by context `1`. -/
theorem pBig_formX_ctx {h : Hw} {s : State} {st : Step} (hf : PBigFormX h s st) :
    st.ctx = 0 ∨ st.ctx = 1 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
    cases heq <;>
    first
      | exact Or.inl (by assumption)
      | exact Or.inl rfl
      | exact Or.inr rfl

/-- A classified step using a handle is performed by context `0` without a hardware
    fault, or by context `1`. -/
theorem pBig_formX_capUsed {h : Hw} {s : State} {st : Step} (hf : PBigFormX h s st)
    {u : Cap} (hu : st.capUsed = some u) :
    (st.ctx = 0 ∧ st.ofHw = false) ∨ st.ctx = 1 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
    cases heq <;>
    first
      | exact Or.inl ⟨by assumption, rfl⟩
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr rfl
      | cases hu

/-- A classified step ending a cell is performed by context `0` without a hardware
    fault. -/
theorem pBig_formX_capEnded {h : Hw} {s : State} {st : Step} (hf : PBigFormX h s st)
    {e : Cap} (he : st.capEnded = some e) :
    st.ctx = 0 ∧ st.ofHw = false := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
    cases heq <;>
    first
      | exact ⟨by assumption, rfl⟩
      | exact ⟨rfl, rfl⟩
      | cases he

/-- A classified mark step is by context `0` at point `0`. -/
theorem pBig_formX_mark_ctx {h : Hw} {s : State} {c : Ctx} {p : Nat}
    (hf : PBigFormX h s (.mark c p)) : c = 0 ∧ p = 0 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- A classified requirement step is by context `0` at point `0`. -/
theorem pBig_formX_require_ctx {h : Hw} {s : State} {c : Ctx} {p : Nat}
    (hf : PBigFormX h s (.require c p)) : c = 0 ∧ p = 0 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
    cases heq
  exact ⟨rfl, rfl⟩

/-- A classified step ending a context is by context `0`. -/
theorem pBig_formX_endCtx_ctx {h : Hw} {s : State} {c : Ctx}
    (hf : PBigFormX h s (.endCtx c)) : c = 0 := by
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
    cases heq
  exact rfl

/-- Program order gives happens-before. -/
theorem pBig_hb_po {run : Run} {i j : Nat} {a b : Step} (hij : i < j)
    (hi : run[i]? = some a) (hj : run[j]? = some b) (hctx : a.ctx = b.ctx)
    (h1 : a.ofHw = false) (h2 : b.ofHw = false) : StepHb run i j :=
  StepHb.po hij hi hj hctx h1 h2

/-- A step happens before a later crash. -/
theorem pBig_hb_before_crash {run : Run} {i k : Nat} {a : Step} (hik : i < k)
    (hi : run[i]? = some a) (hk : run[k]? = some Step.crash) : StepHb run i k :=
  StepHb.sync ⟨hik, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a, hi⟩, hk⟩)))⟩

/-- A crash happens before a later step. -/
theorem pBig_hb_after_crash {run : Run} {k j : Nat} {b : Step} (hkj : k < j)
    (hk : run[k]? = some Step.crash) (hj : run[j]? = some b) : StepHb run k j :=
  StepHb.sync ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, ⟨b, hj⟩⟩))))⟩

/-- A crash between two steps orders them. -/
theorem pBig_hb_crash_between {run : Run} {i k j : Nat} {a b : Step}
    (hik : i < k) (hkj : k < j) (hk : run[k]? = some Step.crash)
    (hi : run[i]? = some a) (hj : run[j]? = some b) : StepHb run i j :=
  StepHb.trans (pBig_hb_before_crash hik hi hk) (pBig_hb_after_crash hkj hk hj)

/-- Race freedom of a `p_big` run: every race-relevant pair is ordered by program
    order within context `0` (the segments are sequential), except a use of a cell
    by a step of context `1` and a later end of that cell, which the run hypothesis
    orders by an intervening crash; and the end, switch and erasure orders of
    `RaceFree` are program-order orders within context `0`. -/
theorem pBig_raceFree_of_reaches {M : CodeModel} {h : Hw}
    (hclass : PBigStepClass (M := M) h) (hE : M.elaborate = elaborateText)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) (M.init p_big) es u)
    (hrun : PBigRunOk (M.start p_big) (emitted CEv.emit es)) :
    RaceFree (M.start p_big) (emitted CEv.emit es) := by
  have hinv0 : PBigInv (M.init p_big) := pBigInv_init hE
  have hstep : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st →
      (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
      PBigFormX h ((M.start p_big).after ((emitted CEv.emit es).take k)) st := by
    intro k st hk
    have hres := pBig_run_step hclass hinv0 hr hk
    rw [pBig_init_ref] at hres
    exact hres
  refine ⟨?_, ?_, ?_, ?_⟩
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
    · rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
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
          rcases hstep hri with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
          · cases heq
            cases hi
          · cases hi
          · rcases hstep hrj with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfj
            · cases hj
            · cases hj
            · have hcap := pBig_formX_capEnded hfj hj
              rcases pBig_formX_capUsed hfi hi with ⟨hctxi, hofi⟩ | hctxi
              · exact hnhb (pBig_hb_po hij hri hrj (hctxi.trans hcap.1.symm) hofi hcap.2)
              · have hijne : i ≠ j := by omega
                have hraw : PBigRaceRaw (M.start p_big) (emitted CEv.emit es) i j :=
                  Or.inr (Or.inl ⟨uu, ee, by rw [hri]; exact hi, by rw [hrj]; exact hj,
                    hloc, hgen, hij⟩)
                obtain ⟨k, hkbet, hkcrash⟩ := hrun.1 i j hijne
                  (Or.inl ⟨sti, hri, hctxi⟩) hraw
                rcases hkbet with ⟨hik, hkj⟩ | ⟨hjk, hki⟩
                · exact hnhb (pBig_hb_crash_between hik hkj hkcrash hri hrj)
                · omega
    · rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_wrap_formX hfi
        subst hc
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hrj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
          · cases heq
            cases hj
          · cases hj
          · have hcap := pBig_formX_capEnded hfj hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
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
        rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
        · cases heq
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfi.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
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
        rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
        · cases heq
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfi.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
            cases heq <;>
            first
              | exact ⟨rfl, rfl⟩
              | cases hwi
      have hctxj : rj.ctx = 0 ∧ rj.ofHw = false := by
        rcases hstep hj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
        · cases heq
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfj.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
            cases heq <;>
            first
              | exact ⟨rfl, rfl⟩
              | (rcases hrj with hrr | hrr <;> cases hrr)
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hnhb1 (pBig_hb_po hlt hi hj (hctxi.1.trans hctxj.1.symm) hctxi.2 hctxj.2)
      · exact absurd heq hne
      · exact hnhb2 (pBig_hb_po hgt hj hi (hctxj.1.trans hctxi.1.symm) hctxj.2 hctxi.2)
    · rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
      · obtain ⟨hc, -, -, -, -, -⟩ := pBig_ctEq_formX hfi
        subst hc
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hrj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
          · cases heq
            cases hj
          · cases hj
          · have hcap := pBig_formX_capEnded hfj hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · rcases hstep hi with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfi
      · obtain ⟨hc, -, -, -, -, -, -, -⟩ := pBig_crypto_formX hfi
        subst hc
        cases hrj : (emitted CEv.emit es)[j]? with
        | none =>
          rw [hrj] at hj
          cases hj
        | some stj =>
          rw [hrj] at hj
          simp only [Option.bind_some] at hj
          rcases hstep hrj with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfj
          · cases heq
            cases hj
          · cases hj
          · have hcap := pBig_formX_capEnded hfj hj
            exact hnhb (pBig_hb_po hij hi hrj hcap.1.symm rfl hcap.2)
    · have hctxi : ri.ctx = 0 ∧ ri.ofHw = false := by
        rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
        · cases heq
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases hfi.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ |
    ⟨m', heq, -⟩ | heq |
    ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
    ⟨base', size', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
    ⟨label', kind', purpose', dd'', layout', exec', heq⟩ |
    ⟨cap', dd'', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨dst', cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ | ⟨key', purpose', dd'', cell'', heq, -⟩ |
    ⟨key', dest'', dcell', dcap', heq, -⟩ | ⟨aa'', bb', dd'', heq, -⟩ |
    ⟨o', heq, -⟩ | heq |
    heq | heq |
    heq | heq |
    heq | ⟨heq, -⟩ |
    ⟨heq, -⟩ | heq |
    ⟨m', ch', heq, -⟩ | ⟨m', heq, -⟩ |
    heq |
    ⟨dd''', cap', heq, -⟩ <;>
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
          have hstep_eq : ri = .erase c' ee := Option.some.inj (hi.symm.trans hj)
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
    · have hc0 : c = 0 := pBig_formX_endCtx_ctx hfi
      subst hc0
      cases hrf : (emitted CEv.emit es)[f]? with
      | none =>
        rw [hrf] at hfbind
        cases hfbind
      | some stf =>
        rw [hrf] at hfbind
        simp only [Option.bind_some] at hfbind
        rcases hstep hrf with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hff
        · cases heq
          cases hfbind
        · cases hfbind
        · have hcap := pBig_formX_capEnded hff hfbind
          exact pBig_hb_po hfilt hrf hi hcap.1 hcap.2 rfl
  · intro i c d' z cz e hi hz hlt _
    rcases hstep hi with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfi
    · cases heq
    · cases heq
    · rcases pBig_switch_formX hfi with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> subst hc
      · rcases hstep hz with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfz
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfz
          subst hc'
          exact pBig_hb_po hlt hz hi rfl rfl rfl
      · rcases hstep hz with ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | hfz
        · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfz
          subst hc'
          exact pBig_hb_po hlt hz hi rfl rfl rfl
  · intro w z c v ev a d cz e hw _ hz hlt _ _ _
    rcases hstep hw with ⟨d0, rd, rfl⟩ | ⟨cell0, w0, rfl⟩ | hfw
    · obtain ⟨hc, -, -, -, -, -⟩ := pBig_access_formX hfw
      subst hc
      rcases hstep hz with ⟨d, rd, heq⟩ | ⟨cell, w, heq⟩ | hfz
      · cases heq
      · cases heq
      · obtain ⟨hc', hUs, hwrite⟩ := pBig_erase_formX hfz
        subst hc'
        exact pBig_hb_po hlt hw hz rfl rfl rfl

/-- The mark-before-requirement order of a `p_big` run, from the run hypothesis and
    program order within context `0`. -/
theorem pBig_requiredOrdered_of_reaches {M : CodeModel} {h : Hw}
    (hclass : PBigStepClass (M := M) h) (hE : M.elaborate = elaborateText)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) (M.init p_big) es u)
    (hrun : PBigRunOk (M.start p_big) (emitted CEv.emit es)) :
    RequiredOrdered (emitted CEv.emit es) := by
  have hinv0 : PBigInv (M.init p_big) := pBigInv_init hE
  have hstep : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st →
      (∃ d rd, st = Step.tick 0 d rd) ∨ (∃ cell w, st = Step.touch 0 cell w) ∨
      PBigFormX h ((M.start p_big).after ((emitted CEv.emit es).take k)) st := by
    intro k st hk
    have hres := pBig_run_step hclass hinv0 hr hk
    rw [pBig_init_ref] at hres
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
      subst hp'
      exact ⟨j, 0, hjmark, pBig_hb_po hjlt hjmark hi rfl rfl rfl, hcrash⟩


end Gabbro.Core.Goal.M1
