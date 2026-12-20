module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmMain2A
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

/-- The free-start A guarantees conjunct at `p_preempt`: every run from a catalogue-
    conformant admissible start at the declared domains and region keeps every guarantee. -/
theorem k3m1_preempt_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_preempt h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_preempt →
      s.durRegion = durableOfText p_preempt → AdmissibleCtl (M.code p_preempt) ctl →
    ∀ {es u}, ReachesBy (M.step p_preempt h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_preempt h s es := by
  intro h _hrows hf hc s ctl hs hdom hdurr hctl es u hr
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pPreempt_declAt
  have hdurable : durableOfText p_preempt = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pPreempt_declAt
    exact hd
  have hinit : PmInvFree ⟨s, ctl, fun _ => 0, []⟩ :=
    pmInvFree_init hE hs hdom (hdurr.trans hdurable) hctl
  have hr' : ReachesBy (CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h)
      ⟨s, ctl, fun _ => 0, []⟩ es u := by
    rwa [pm_step_of_free hE h] at hr
  obtain ⟨-, -, hallowed⟩ := pm_a_class_free hf hc hinit hr'
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := pm_cells_none_after_free (init := s) (fun l => congrFun hs.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := pm_cells_none_after_free (init := s) (fun l => congrFun hs.1 l)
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
    · refine pm_allSteps_transfer_free hf hc ?_ hinit hr'
      intro u hu e v hstep k st hk
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend⟩ := hu.1
      obtain ⟨-, hev, -⟩ := cstep_pm_class_free hf hc hu hstep
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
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
        have hfound : ∃ c via ev, (c, via, ev) ∈ u.ref.devPending ∧ ev.loc = l := ho.2
        obtain ⟨c1, via1, ev1, hmemd, -⟩ := hfound
        rw [hpend] at hmemd
        cases hmemd
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_transfer_free hf hc (pm_hPmem_free hf hc) hinit hr'
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro | exact rfl | (show Flows 0 0; rfl))
    · refine ⟨pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
        fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
          absurd rfl (pm_allowed_ne_free_wrap (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
          absurd rfl (pm_allowed_ne_free_wrap (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
          absurd rfl (pm_allowed_ne_free_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_transfer_free hf hc (pm_confinement_hP_free hf hc) hinit hr'
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi hcap _ _ _ _ =>
        (pm_allSteps_transfer_free (P := fun s r => ∀ c' cap, r = .endCtx c' → cap ∈ s.held c' → False)
          hf hc (pm_hPrace_free hf hc) hinit hr' i (.endCtx c) hi c cap rfl
          hcap).elim,
        fun i c d' z cz e hi _ _ =>
          absurd rfl (pm_allowed_ne_free_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
          absurd rfl (pm_allowed_ne_free_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
          absurd rfl (pm_allowed_ne_free_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c10, v10, ev10, a10, d10, l10, cw, vw, ew, hi, hj, hloc, hne, hfind, hewloc, -, -⟩ |
        ⟨l11, cw, vw, ew, c11, v11, ev11, a11, d11, hi, hj, hloc, hne, hfind, hewloc, -, -⟩ |
        ⟨_, _, _, _, _, _, hj, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, hj, _, _, _, _, _, _⟩)
      · exact pm_allowed_ne_free_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_bind_capUsed_false_free hallowed hu
      · exact pm_allowed_ne_free_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_free_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_free_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact pm_allowed_not_writesMem_free (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact pm_allowed_ne_free_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_free_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact pm_allowed_ne_free_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · have hpendj : (s.after (List.take j (emitted CEv.emit es))).devPending = [] :=
          pm_allSteps_transfer_free (P := fun s _ => s.devPending = []) hf hc
            (pm_hPdevPending_free hf hc) hinit hr' j _ hj
        rw [hpendj] at hfind
        cases hfind
      · have hpendi : (s.after (List.take i (emitted CEv.emit es))).devPending = [] :=
          pm_allSteps_transfer_free (P := fun s _ => s.devPending = []) hf hc
            (pm_hPdevPending_free hf hc) hinit hr' i _ hi
        rw [hpendi] at hfind
        cases hfind
      · exact pm_allowed_ne_free_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact pm_allowed_ne_free_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      change (Decl.ofText p_preempt).budget d = some b at hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (pm_allowed_ne_free_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_allowed_free hallowed (by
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
        · intro c d hsw
          exact absurd hsw (pm_allowed_ne_free_switchDomain hr))
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro | exact pm_not_outside _ | exact hdevice)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (pm_allowed_ne_free_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      pm_allSteps_transfer_free hf hc (pm_hPspawn_free hf hc) hinit hr',
      pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      pm_allSteps_allowed_free hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)⟩
  · exact pm_allSteps_allowed_free hallowed (by
      intro s r hr
      rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
        ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    change (Decl.ofText p_preempt).protocol ch = some ts at hch
    rw [hproto ch] at hch
    cases hch
  · exact pm_allSteps_allowed_free hallowed (by
      intro s r hr
      rcases hr with rfl | rfl | ⟨q₁, rfl⟩ | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
        ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (Decl.ofText p_preempt).reach _ = some rr at hr'
            rw [hreach] at hr'
            cases hr')
  · exact pm_allSteps_transfer_free hf hc (pm_crashScoped_hP_free hf hc) hinit hr'
  · exact pm_allSteps_transfer_free hf hc (pm_hPswitch_free hf hc) hinit hr'


end Gabbro.Core.Goal.M1
