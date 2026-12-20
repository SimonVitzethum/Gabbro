module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.GuaranteesA
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The A guarantees at `p_spawnjoin` (assignment K3-W6), assembled from the allowed-step
  classification: the step-wise guarantees from `SjAllowedStep`, and leak freedom, spawn-once,
  declared switches and the held-handle clause of race freedom through the transfer lemma of
  `GuaranteesA`.
-/

/-- The A guarantees at `p_spawnjoin` under an elaboration pinning: every run keeps every
    guarantee. Most guarantees are discharged step-wise from the allowed steps; leak freedom,
    spawn-once and declared switches go through the transfer lemma at the state before the
    emitting event. -/
theorem k3m1_spawnjoin_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_spawnjoin h) (hf : h.faults = false)
    (hc : h.cpuFaults = false) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_spawnjoin h) (M.init p_spawnjoin) es u) :
    M.AGuarantees p_spawnjoin h es := by
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pSpawnJoin_declAt
  obtain ⟨-, -, hallowed⟩ := sj_a_class_of hE hrows hr
  have hdurable : durableOfText p_spawnjoin = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pSpawnJoin_declAt
    exact hd
  have hstart : M.start p_spawnjoin =
      State.empty (domainsOfText p_spawnjoin) none := by
    show State.empty (domainsOfText p_spawnjoin) (durableOfText p_spawnjoin) = _
    rw [hdurable]
  have hr' : ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h)
      (codeInit (elaborateText p_spawnjoin) (domainsOfText p_spawnjoin) none) es u := by
    rwa [sj_init_of hE, sj_step_of hE] at hr
  have hdisj : DisjointRun (M.start p_spawnjoin) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := sj_cells_none_after (init := M.start p_spawnjoin) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := sj_cells_none_after (init := M.start p_spawnjoin) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hPmem : ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s r => match r with
          | .endCtx c => (∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell →
              cap.gen = cell.gen → s.started (s.creator cap.loc cap.gen) = true →
              cell.state ≠ .live) ∧ (∀ l r, s.locks l ≠ some (c, r)) ∧
            (∀ l, s.ticket c l = none)
          | .switchDomain c _ => (∀ cap ∈ s.held c, ∀ cell, s.cells cap.loc = some cell →
              cap.gen = cell.gen → s.started (s.creator cap.loc cap.gen) = true →
              cell.state ≠ .live) ∧ (∀ l r, s.locks l ≠ some (c, r)) ∧
            (∀ l, s.ticket c l = none)
          | .preempt _ c' => (∀ l r, s.locks l ≠ some (c', r)) ∧ (∀ l, s.ticket c' l = none)
          | _ => True) (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hstep
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlocks, htickets, hheld, -⟩ := hu.1
    rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ |
      ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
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
        Option.some.injEq] at hk <;> subst hk
      · have hcap0 : ∀ cap ∈ u.ref.held 1, ∀ cell, u.ref.cells cap.loc = some cell →
            cap.gen = cell.gen → u.ref.started (u.ref.creator cap.loc cap.gen) = true →
            cell.state ≠ .live := by
          intro cap hcap
          rw [hheld 1] at hcap
          exact (List.not_mem_nil hcap).elim
        have hlock0 : ∀ l r, u.ref.locks l ≠ some (1, r) := by
          intro l r hlock
          rw [hlocks l] at hlock
          cases hlock
        exact ⟨hcap0, hlock0, fun l => htickets 1 l⟩
      · exact True.intro
      · exact True.intro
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
  have hPspawn : ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s r => match r with
          | .spawn _ c' _ => s.started c' = false
          | _ => True) (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hstep
    rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, hst1⟩ |
      ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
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
        Option.some.injEq] at hk <;> subst hk
      · exact hst1
      · exact True.intro
      · exact True.intro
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
  have hPswitch : ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        switchDeclaredAt (Decl.ofText p_spawnjoin) (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hstep
    rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ |
      ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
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
        Option.some.injEq] at hk <;> subst hk
      · exact (hu.1.2.2.2.2.1 1).symm
      · exact True.intro
      · exact True.intro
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
  have hPrace : ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s r => ∀ c' cap, r = .endCtx c' → cap ∈ s.held c' → False)
          (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hstep
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hheld, -⟩ := hu.1
    rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ |
      ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
      simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
        List.nil_append] at hk
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk
      · intro c' cap hst hcap
        cases hst
        have hcap' : cap ∈ u.ref.held 1 := hcap
        rw [hheld 1] at hcap'
        exact (List.not_mem_nil hcap').elim
      · intro c' cap hst _; cases hst
      · intro c' cap hst _; cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> intro c' cap hst _ <;> cases hst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · rw [hstart]
      exact sj_allSteps_transfer hf hc hPmem sjInv_init hr'
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact rfl)
    · refine ⟨sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
          absurd rfl (sj_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
          absurd rfl (sj_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
          absurd rfl (sj_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · rw [hstart]
      exact sj_allSteps_transfer hf hc (sj_confinement_hP hf hc) sjInv_init hr'
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi hcap _ _ _ _ =>
        (sj_allSteps_transfer (P := fun s r => ∀ c' cap, r = .endCtx c' → cap ∈ s.held c' → False)
          hf hc hPrace sjInv_init hr' i (.endCtx c) hi c cap rfl
          (by rwa [hstart] at hcap)).elim,
        fun i c d' z cz e hi _ _ =>
          absurd rfl (sj_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
          absurd rfl (sj_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
          absurd rfl (sj_allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, -, -, -, -⟩ |
        ⟨c, v, ev, c', e, hi, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e, hi, hj, -, -, -, -, -, -⟩)
      · exact sj_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact sj_allowed_bind_capUsed_false hallowed hu
      · exact sj_allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact sj_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact sj_allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact sj_allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact sj_allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact sj_allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact sj_allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact sj_allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact sj_allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact sj_allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact sj_allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      change (Decl.ofText p_spawnjoin).budget d = some b at hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (sj_allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;>
          first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        refine ⟨?_, ?_, ?_⟩
        · intro d lim hlim
          change (Decl.ofText p_spawnjoin).memLimit d = some lim at hlim
          rw [hmem d] at hlim
          cases hlim
        · intro l lim c rank hlim _
          change (Decl.ofText p_spawnjoin).holdLimit l = some lim at hlim
          rw [hhold l] at hlim
          cases hlim
        · intro c d hsw
          exact absurd hsw (sj_allowed_ne_switchDomain hr))
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact sj_not_outside 1)
  · refine ⟨hdisj, fun i j c c' l r r' _ hi =>
      absurd rfl (sj_allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi))),
      sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      by rw [hstart]; exact sj_allSteps_transfer hf hc hPspawn sjInv_init hr',
      sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      sj_allSteps_allowed hallowed (by
        intro s r hr
        rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
          ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)⟩
  · exact sj_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
        ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ <;>
        first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    change (Decl.ofText p_spawnjoin).protocol ch = some ts at hch
    rw [hproto ch] at hch
    cases hch
  · exact sj_allSteps_allowed hallowed (by
      intro s r hr
      rcases hr with rfl | rfl | rfl | rfl | ⟨c, d, rd, rfl, -⟩ | ⟨c, cell, w, rfl, -⟩ |
        ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ <;>
        first | exact True.intro |
          exact fun rr hr' => by
            change (Decl.ofText p_spawnjoin).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · rw [hstart]
    exact sj_allSteps_transfer hf hc (sj_crashScoped_hP hf hc) sjInv_init hr'
  · rw [hstart]
    exact sj_allSteps_transfer hf hc hPswitch sjInv_init hr'


end Gabbro.Core.Goal.M1
