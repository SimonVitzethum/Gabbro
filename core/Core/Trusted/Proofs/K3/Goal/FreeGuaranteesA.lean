module

public import Core.Trusted.Proofs.K3.Goal.FreeRunsA

/- The A guarantees at `p0` from a free start: every step is allowed-free, and the declarations
   of `p0` admit no budget, limit, protocol or reach, so every leg closes as at the empty start. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Every step of a run satisfying a per-step predicate at every allowed free-start step
    satisfies it in the run. -/
theorem allStepsFree_allowed {init : State} {run : Run} (hallowed : ∀ r ∈ run, AllowedStepFree r)
    {P : State → Step → Prop} (hP : ∀ s r, AllowedStepFree r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed free-start step creates a cell, and a crash maps no cell into being: after any
    allowed free run from a cell-free state every cell is still absent. -/
theorem cellsNoneAfterFree {init : State} (hinit : ∀ l, init.cells l = none) {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepFree r) : ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) = none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

theorem k3_aGuaranteesFree : ∀ p h, M0.accepts p → M0.rowsHold p h → h.faults = false →
    h.cpuFaults = false → ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s →
      s.dom = M0.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M0.code p) ctl →
      ∀ {es u}, ReachesBy (M0.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u →
      M0.AGuaranteesFrom p h s es := by
  intro p h haccept _ hf hc s ctl hs hdom hdur hctl es u hr
  have hp : p = p0 := (m0_accepts_iff p).mp haccept
  subst hp
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -⟩ := p0_declAt
  obtain ⟨-, -, hallowed⟩ := a_class_free hf hc (p0InvFree_init hs hdom hdur hctl) hr
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cellsNoneAfterFree (init := s) (fun l => (p0InvFree_init hs hdom hdur hctl).1.2.2.2.2.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cellsNoneAfterFree (init := s) (fun l => (p0InvFree_init hs hdom hdur hctl).1.2.2.2.2.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, hmlab⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact rfl |
            (show m.label &&& 0 = m.label; rw [hmlab]; decide)),
      ⟨allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowedFree_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowedFree_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowedFree_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, _, _, _, _⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, _, _, _, _⟩ |
        ⟨c, v, ev, c', e', hi, hj, -, -, _, _⟩ |
        ⟨l, cw, vw, ew, c', e', hi, hj, -, -, _, _, _, _⟩)
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_bind_capUsed_false hallowed hu
      · exact allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowedFree_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowedFree_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_drainDev (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_devWrite (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_drainDev (hallowed _ (List.mem_of_getElem? hi)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowedFree_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (allowedFree_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro),
      allStepsFree_allowed hallowed (by
        intro s r hr
        rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)⟩
  · exact allStepsFree_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allStepsFree_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (M0.decl p0).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allStepsFree_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap), fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allStepsFree_allowed hallowed (by
      intro s r hr
      rcases hr with ⟨m, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> exact True.intro)

end Gabbro.Core.Goal
