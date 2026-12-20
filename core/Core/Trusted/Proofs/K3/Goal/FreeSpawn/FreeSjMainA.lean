module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreeSjGuaranteesA
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The free-start A guarantees at `p_spawnjoin`, assembled from the free-start allowed-step
  classification as in the canonical assembly: the step-wise guarantees from
  `SjAllowedStep`, and leak freedom, spawn-once, declared switches and the held-handle
  clause of race freedom through the free-start transfer lemma.
-/

/-- The free-start A guarantees conjunct at `p_spawnjoin`: every run from a catalogue-
    conformant admissible start at the declared domains and region keeps every guarantee. -/
theorem k3m1_spawnjoin_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_spawnjoin h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_spawnjoin →
      s.durRegion = durableOfText p_spawnjoin → AdmissibleCtl (M.code p_spawnjoin) ctl →
    ∀ {es u}, ReachesBy (M.step p_spawnjoin h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_spawnjoin h s es := by
  intro h _hrows hf hc s ctl hs hdom hdurr hctl es u hr
  obtain ⟨-, -, hproto, hreach, hbudget, hmem, hhold, hrecover, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pSpawnJoin_declAt
  have hdurable : durableOfText p_spawnjoin = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pSpawnJoin_declAt
    exact hd
  have hinit : SjInvFree ⟨s, ctl, fun _ => 0, []⟩ :=
    sjInvFree_init hE hs hdom (hdurr.trans hdurable) hctl
  have hr' : ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h)
      ⟨s, ctl, fun _ => 0, []⟩ es u := by
    rwa [sj_step_of hE h] at hr
  obtain ⟨-, -, hallowed⟩ := sj_a_class_free hf hc hinit hr'
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := sj_cells_none_after (init := s) (fun l => congrFun hs.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := sj_cells_none_after (init := s) (fun l => congrFun hs.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hPmem : ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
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
    obtain ⟨-, hev, -⟩ := cstep_sj_class_free hf hc hu hstep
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
  have hPspawn : ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s r => match r with
          | .spawn _ c' _ => s.started c' = false
          | _ => True) (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class_free hf hc hu hstep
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
  have hPswitch : ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        switchDeclaredAt (Decl.ofText p_spawnjoin) (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class_free hf hc hu hstep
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
  have hPrace : ∀ {u : CSys} (hu : SjInvFree u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s r => ∀ c' cap, r = .endCtx c' → cap ∈ s.held c' → False)
          (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class_free hf hc hu hstep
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
    · exact sj_allSteps_transfer_free hf hc hPmem hinit hr'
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
    · exact sj_allSteps_transfer_free hf hc (sj_confinement_hP_free hf hc) hinit hr'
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
        (sj_allSteps_transfer_free (P := fun s r => ∀ c' cap, r = .endCtx c' → cap ∈ s.held c' → False)
          hf hc hPrace hinit hr' i (.endCtx c) hi c cap rfl
          hcap).elim,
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
        ⟨c, v, ev, c', e', hi, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e', hi, hj, -, -, -, -, -, -⟩)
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
      · exact sj_allowed_ne_devWrite (hallowed _ (List.mem_of_getElem? hi)) rfl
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
      sj_allSteps_transfer_free hf hc hPspawn hinit hr',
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
  · exact sj_allSteps_transfer_free hf hc (sj_crashScoped_hP_free hf hc) hinit hr'
  · exact sj_allSteps_transfer_free hf hc hPswitch hinit hr'


end Gabbro.Core.Goal.M1
