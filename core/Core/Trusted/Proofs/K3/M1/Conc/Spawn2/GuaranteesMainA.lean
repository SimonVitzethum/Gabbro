module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.GuaranteesMain2A
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The A guarantees at `p_preempt` (assignment K3-W6), assembled from the allowed-step
  classification: the step-wise guarantees from `PmAllowedStep`, and leak freedom, spawn-once,
  declared switches and the held-handle clause of race freedom through the transfer lemma of
  `GuaranteesA`.
-/

/-- The A guarantees at `p_preempt` under an elaboration pinning: every run keeps every
    guarantee. Most guarantees are discharged step-wise from the allowed steps; leak freedom,
    spawn-once and declared switches go through the transfer lemma at the state before the
    emitting event. -/
theorem k3m1_preempt_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_preempt h) (hf : h.faults = false)
    (hc : h.cpuFaults = false) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_preempt h) (M.init p_preempt) es u) :
    M.AGuarantees p_preempt h es := by
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pPreempt_declAt
  obtain ⟨-, -, hallowed⟩ := pm_a_class_of hE hrows hr
  have hdurable : durableOfText p_preempt = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pPreempt_declAt
    exact hd
  have hstart : M.start p_preempt =
      State.empty (domainsOfText p_preempt) none := by
    show State.empty (domainsOfText p_preempt) (durableOfText p_preempt) = _
    rw [hdurable]
  have hr' : ReachesBy (CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h)
      (codeInit (elaborateText p_preempt) (domainsOfText p_preempt) none) es u := by
    rwa [pm_init_of_class hE, pm_step_of_class hE] at hr
  have hdisj : DisjointRun (M.start p_preempt) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := pm_cells_none_after (init := M.start p_preempt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := pm_cells_none_after (init := M.start p_preempt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hdevice : (M.decl p_preempt).device 2 = false := by
    show (Decl.ofText p_preempt).device 2 = false
    rw [p_preempt, decl_device_printTextOf pPreempt_declPrintable pPreempt_textOk pPreempt_ne]
    simp only [pPreemptD, List.any_cons, List.any_nil, Bool.or_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstart]
      refine pm_allSteps_transfer hf hc ?_ pmInv_init hr'
      intro u hu e v hstep k st hk
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend⟩ := hu.1
      obtain ⟨-, hev, -⟩ := cstep_pm_class hf hc hu hstep
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -, -, -⟩ | ⟨d, cell, w, shp, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
          List.nil_append] at hk
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk
        have ho : OutsideStep (Decl.ofText p_preempt) h h.confined h.faults h.crashes u.ref
            (Step.drainDev l) := by
          cases hstep with
          | env ho => exact ho
        obtain ⟨-, c, ev, hmem, -⟩ := ho
        rw [hpend] at hmem
        cases hmem
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro)
    · rw [hstart]
      exact pm_allSteps_transfer hf hc (pm_hPmem hf hc) pmInv_init hr'
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> first | exact True.intro | exact rfl)
    · refine ⟨pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro),
        fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
          absurd rfl (pm_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
          absurd rfl (pm_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
          absurd rfl (pm_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro)
    · rw [hstart]
      exact pm_allSteps_transfer hf hc (pm_confinement_hP hf hc) pmInv_init hr'
    · rw [hstart]
      refine pm_allSteps_transfer hf hc ?_ pmInv_init hr'
      intro u hu e v hstep k st hk
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend⟩ := hu.1
      obtain ⟨-, hev, -⟩ := cstep_pm_class hf hc hu hstep
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -, -, -⟩ | ⟨d, cell, w, shp, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
          List.nil_append] at hk
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk
        have ho : OutsideStep (Decl.ofText p_preempt) h h.confined h.faults h.crashes u.ref
            (Step.drainDev l) := by
          cases hstep with
          | env ho => exact ho
        obtain ⟨-, c, ev, hmem, -⟩ := ho
        rw [hpend] at hmem
        cases hmem
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e shp hi hcap _ _ _ _ =>
        (pm_allSteps_transfer (P := fun s r => ∀ c' cap shp, r = .endCtx c' shp → cap ∈ s.held c' → False)
          hf hc (pm_hPrace hf hc) pmInv_init hr' i (.endCtx c shp) hi c cap shp rfl
          (by rwa [hstart] at hcap)).elim,
        fun i c d' z cz e _shp hi _ _ =>
          absurd rfl (pm_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
          absurd rfl (pm_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e _shp hi _ _ _ _ _ =>
          absurd rfl (pm_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩)
      · exact pm_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_bind_capUsed_false hallowed hu
      · exact pm_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact pm_allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact pm_allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      change (Decl.ofText p_preempt).budget d = some b at hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (pm_allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · rw [hstart]
      refine pm_allSteps_transfer hf hc ?_ pmInv_init hr'
      intro u hu e v hstep k st hk
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend⟩ := hu.1
      obtain ⟨-, hev, -⟩ := cstep_pm_class hf hc hu hstep
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -, -, -⟩ | ⟨d, cell, w, shp, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
          List.nil_append] at hk
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk
        have ho : OutsideStep (Decl.ofText p_preempt) h h.confined h.faults h.crashes u.ref
            (Step.drainDev l) := by
          cases hstep with
          | env ho => exact ho
        obtain ⟨-, c, ev, hmem, -⟩ := ho
        rw [hpend] at hmem
        cases hmem
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        refine ⟨?_, ?_, ?_⟩
        · intro d lim hlim
          change (Decl.ofText p_preempt).memLimit d = some lim at hlim
          rw [hmem d] at hlim
          cases hlim
        · intro l lim c rank hlim _
          change (Decl.ofText p_preempt).holdLimit l = some lim at hlim
          rw [hhold l] at hlim
          cases hlim
        · intro c d _shp hsw
          exact absurd hsw (pm_allowed_ne_switchDomain hr))
    · rw [hstart]
      refine pm_allSteps_transfer hf hc ?_ pmInv_init hr'
      intro u hu e v hstep k st hk
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend⟩ := hu.1
      obtain ⟨-, hev, -⟩ := cstep_pm_class hf hc hu hstep
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -, -, -⟩ | ⟨d, cell, w, shp, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
          List.nil_append] at hk
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;> exact True.intro
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk
        have ho : OutsideStep (Decl.ofText p_preempt) h h.confined h.faults h.crashes u.ref
            (Step.drainDev l) := by
          cases hstep with
          | env ho => exact ho
        obtain ⟨-, c, ev, hmem, -⟩ := ho
        rw [hpend] at hmem
        cases hmem
    · exact pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> first | exact True.intro | exact pm_not_outside _ | exact hdevice)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (pm_allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro),
      pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro),
      by rw [hstart]; exact pm_allSteps_transfer hf hc (pm_hPspawn hf hc) pmInv_init hr',
      pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro),
      pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro),
      pm_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;> exact True.intro)⟩
  · exact pm_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
        ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    change (Decl.ofText p_preempt).protocol ch = some ts at hch
    rw [hproto ch] at hch
    cases hch
  · exact pm_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | rfl | rfl | rfl | ⟨_shp, rfl⟩ | ⟨_shp, rfl⟩ | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
        ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨ld, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (Decl.ofText p_preempt).reach _ = some rr at hr'
            rw [hreach] at hr'
            cases hr')
  · rw [hstart]
    exact pm_allSteps_transfer hf hc (pm_crashScoped_hP hf hc) pmInv_init hr'
  · rw [hstart]
    exact pm_allSteps_transfer hf hc (pm_hPswitch hf hc) pmInv_init hr'


end Gabbro.Core.Goal.M1
