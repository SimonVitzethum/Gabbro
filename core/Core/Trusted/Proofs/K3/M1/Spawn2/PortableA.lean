module

public import Core.Trusted.Proofs.K3.M1.Spawn2.Progresses
public import Core.Trusted.Proofs.K3.A.PortableA
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Portability over machine A at `p_preempt` (assignment K3-W6): every run of A under one
  hardware choice satisfying its rows replays under every other such choice agreeing on the
  rows named in the goal conjunct (on crashes in particular, which `p_preempt` reads), with
  the same threads untimed. The replay keeps the acting steps (their ticks and touches ride
  along with the new durations and touches), answers and crashes, and drops transient runs,
  noise and write-backs; the addresses of contexts `0` and `2`, the started and ended flags
  of context `2`, the ended flag of context `0` and the spawner of context `2` agree
  throughout (the last three are read off the shared address of context `0` in most cases
  and preserved in the rest).
-/

/-- A reference step a replay of `p_preempt` drops: a transient run of any context, noise,
    or a write-back. -/
def PmDropStep (r : Step) : Prop :=
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds) ∨ (∃ cell w, r = .noise cell w) ∨
    ∃ l, r = .writeBack l

/-- Correspondence of the steps of a replayed run of `p_preempt`: dropped steps are gone,
    kept steps are kept (ticks up to duration, touches up to cell and value). -/
inductive PmCorrSteps : List Step → List Step → Prop where
  | nil : PmCorrSteps [] []
  | drop {r : Step} {rs rs' : List Step} (hd : PmDropStep r) (h : PmCorrSteps rs rs') :
      PmCorrSteps (r :: rs) rs'
  | keep {r r' : Step} {rs rs' : List Step} (hk : KeepStep r r') (h : PmCorrSteps rs rs') :
      PmCorrSteps (r :: rs) (r' :: rs')

/-- Correspondence appends. -/
theorem PmCorrSteps.append {rs1 rs2 rs1' rs2' : List Step}
    (h1 : PmCorrSteps rs1 rs1') (h2 : PmCorrSteps rs2 rs2') :
    PmCorrSteps (rs1 ++ rs2) (rs1' ++ rs2') := by
  induction h1 with
  | nil => exact h2
  | drop hd _ ih => exact PmCorrSteps.drop hd ih
  | keep hk _ ih => exact PmCorrSteps.keep hk ih

/-- Reading a dropped step of `p_preempt` survives nowhere. -/
theorem threadSurv_readStep_drop_pm {r : Step} (hr : PmDropStep r)
    {σ : State} {evs : List Ev} {c : Ctx} :
    threadSurvEvs [AB.readStep σ evs r] c = [] := by
  have hnone : ∀ e : Ev, e.timing = true ∨ e.ofHw = true → threadSurvEv c e = none := by
    intro e hbad
    show threadSurvEv c e = none
    by_cases htim : e.timing = true
    · simp only [threadSurvEv, htim, Bool.true_eq_false, and_false, ↓reduceIte, ite_false]
    · have hof : e.ofHw = true := hbad.resolve_left htim
      simp only [threadSurvEv, hof, Bool.true_eq_false, false_and, and_false, ↓reduceIte,
        ite_false]
  rcases hr with ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
  · simp only [threadSurvEvs,
      hnone (AB.readStep σ evs (.spec c0 pc n cell w sc ds)) (Or.inl rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.noise cell w)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.writeBack l)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]

/-- Corresponding runs of `p_preempt` read the same surviving events in every thread,
    provided the two states hold the same handles of context `2` (the preempt step reads
    them). -/
theorem threadSurv_corr_pm {rs rs' : List Step} (hcorr : PmCorrSteps rs rs') :
    ∀ (σ σ' : State) (c : Ctx), σ.held 2 = σ'.held 2 →
      (∀ st ∈ rs, PmAllowedStep st) →
      (∀ st ∈ rs', PmAllowedStep st) →
      threadSurvEvs (AB.readRun σ [] rs) c = threadSurvEvs (AB.readRun σ' [] rs') c := by
  induction hcorr with
  | nil =>
    intro σ σ' c _ _ _
    rfl
  | drop hd _ ih =>
    rename_i r rs0 rs0' hcorr0
    intro σ σ' c hheld2 hallow0 hallow0'
    have htail : ∀ st ∈ rs0, PmAllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact pm_readRun_append_allowed htail
    rw [h1, threadSurvEvs_append, threadSurv_readStep_drop_pm hd, List.nil_append]
    have hheld2' : (r.apply σ).held 2 = σ'.held 2 := by
      rcases hd with ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
        exact hheld2
    exact ih (r.apply σ) σ' c hheld2' htail hallow0'
  | keep hk _ ih =>
    rename_i r r' rs0 rs0' hcorr0
    intro σ σ' c hheld2 hallow0 hallow0'
    have htail : ∀ st ∈ rs0, PmAllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have htail' : ∀ st ∈ rs0', PmAllowedStep st :=
      fun st hst => hallow0' st (List.mem_cons_of_mem _ hst)
    have hhead : PmAllowedStep r := hallow0 r List.mem_cons_self
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact pm_readRun_append_allowed htail
    have h1' : AB.readRun σ' [] (r' :: rs0') =
        [AB.readStep σ' [] r'] ++ AB.readRun (r'.apply σ') [] rs0' := by
      simp only [AB.readRun, List.nil_append]
      exact pm_readRun_append_allowed htail'
    have hsurvHead : threadSurvEvs [AB.readStep σ [] r] c =
        threadSurvEvs [AB.readStep σ' [] r'] c := by
      rcases hk with rfl | ⟨c0, d, d', rd, rfl, rfl⟩ | ⟨c0, x, y, x', y', rfl, rfl⟩
      · rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd₁, rfl, -⟩ |
          ⟨c₁, cell, w, rfl, -⟩ | ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ |
          ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · show threadSurvEvs [AB.readStep σ [] (.preempt 0 2)] c =
            threadSurvEvs [AB.readStep σ' [] (.preempt 0 2)] c
          simp only [AB.readStep, hheld2]
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · exact threadSurv_readStep_tick
      · rw [threadSurv_readStep_touch, threadSurv_readStep_touch]
    have hheld2' : (r.apply σ).held 2 = (r'.apply σ').held 2 := by
      rcases hk with rfl | ⟨c0, d, d', rd, rfl, rfl⟩ | ⟨c0, x, y, x', y', rfl, rfl⟩
      · rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd₁, rfl, -⟩ |
          ⟨c₁, cell, w, rfl, -⟩ | ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ |
          ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ <;>
          first | exact hheld2 | rfl
      · exact hheld2
      · exact hheld2
    rw [h1, h1', threadSurvEvs_append, threadSurvEvs_append, hsurvHead,
      ih (r.apply σ) (r'.apply σ') c hheld2' htail htail']

/-- The startedness of context `2` of invariant states is read off the shared address of
    context `0`. -/
theorem pm_started2_eq_of_pc_eq {s s' : CSys} (hs : PmInv s) (hs' : PmInv s')
    (hpc : (s.ctl 0).pc = (s'.ctl 0).pc) :
    s.ref.started 2 = s'.ref.started 2 := by
  by_cases hsmall : (s.ctl 0).pc = 1 ∨ (s.ctl 0).pc = 2 ∨ (s.ctl 0).pc = 3
  · rw [hs.2.2.1 hsmall, hs'.2.2.1 (by rw [← hpc]; exact hsmall)]
  · have hmem := hs.2.1
    rw [hs.2.2.2.2.2.1 (by omega), hs'.2.2.2.2.2.1 (by omega)]

/-- The endedness of context `2` of invariant states is read off the shared address of
    context `0`. -/
theorem pm_ended2_eq_of_pc_eq {s s' : CSys} (hs : PmInv s) (hs' : PmInv s')
    (hpc : (s.ctl 0).pc = (s'.ctl 0).pc) :
    s.ref.ended 2 = s'.ref.ended 2 := by
  by_cases hsmall : (s.ctl 0).pc = 1 ∨ (s.ctl 0).pc = 2 ∨ (s.ctl 0).pc = 3 ∨ (s.ctl 0).pc = 4
  · rw [hs.2.2.2.2.1 hsmall, hs'.2.2.2.2.1 (by rw [← hpc]; exact hsmall)]
  · have hmem := hs.2.1
    rw [hs.2.2.2.1 (by omega), hs'.2.2.2.1 (by omega)]

/-- Context `0` has not ended at an address other than `7`. -/
theorem pm_ended0_of_pc_ne {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc ≠ 7) :
    u.ref.ended 0 = false := by
  rcases hu.2.2.2.2.2.2.1 with h | h
  · exact h
  · exact absurd h hpc

/-- A control-only acting step of context `0` keeps the endedness and spawner of context `2`
    and the endedness of context `0`. -/
theorem pm_act_none_preserved {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 none false d cell w rd)) v) :
    v.ref.ended 2 = u.ref.ended 2 ∧ v.ref.ended 0 = u.ref.ended 0 ∧
      v.ref.spawner 2 = u.ref.spawner 2 ∧ (v.ctl 2).pc = (u.ctl 2).pc := by
  cases hs with
  | act _ _ _ _ _ hexec =>
    cases hexec <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- An acting step of context `2` comes from a started, unended context `2` (and, for its
    stop form, from a started, unended context `0` for the end). -/
theorem pm_act2_started_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    {r : Step} {vv : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 2 r vv d cell w rd)) v) :
    u.ref.started 2 = true ∧ u.ref.ended 2 = false := by
  cases hs with
  | act _ _ hstarted hended _ _ => exact ⟨hstarted, hended⟩

/-- An ending step of context `0` at `p_preempt` comes from a started, unended context
    `0`. -/
theorem pm_stop0_started_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.endCtx 0)) true d cell w rd)) v) :
    u.ref.started 0 = true ∧ u.ref.ended 0 = false := by
  cases hs with
  | act _ _ hstarted hended _ _ => exact ⟨hstarted, hended⟩

/-- The send step emitted at context `0` at address `2` of `p_preempt` in the form the
    execution rule produces. -/
theorem pm_send2_step_eq {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 2) :
    (some (.send 0 ⟨2, 0, 2⟩ 0 false none) : Option Step) =
      some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0
          (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
           else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
        (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none)) := by
  have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0, pm_lab_zero hu, if_neg (by omega : ¬ (u.ctl 0).pc = 5)]
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
    rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inl hpc)]
  simp only [hregA, hlabA0, hrelA, hctlLabA0, authMsg, ↓reduceIte, Bool.false_and,
    Bool.false_eq_true, joinLabel_zero_zero]

/-- The send step emitted at context `0` at address `6` of `p_preempt` in the form the
    execution rule produces. -/
theorem pm_send6_step_eq {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc = 6) :
    (some (.send 0 ⟨0, 0, 0⟩ 0 false none) : Option Step) =
      some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0
          (((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 then 0
           else ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0))
        (((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) none)) := by
  have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj.2.2.1 0, pm_lab_zero hu, if_neg (by omega : ¬ (u.ctl 0).pc = 5)]
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
    rw [haj.2.1 0, pm_reg_zero hu,
      if_neg (by intro hh; rcases hh with hh | hh | hh <;> omega)]
  simp only [hregA, hlabA0, hrelA, hctlLabA0, authMsg, ↓reduceIte, Bool.false_and,
    Bool.false_eq_true, joinLabel_zero_zero]

/-- The send step emitted at context `2` at address `8` of `p_preempt` in the form the
    execution rule produces. -/
theorem pm_send8_step_eq {u : CSys} (hu : PmInv u) :
    (some (.send 2 ⟨0, 0, 0⟩ 0 false none) : Option Step) =
      some (.send 2 ⟨((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0,
        joinLabel (joinLabel (joinLabel 0
          (((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
          (if false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 then 0
           else ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0))
        (((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab),
        ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0⟩ 0
        (false && ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0)
        (authMsg u.ref 2 ((u.ctl 2).atJoin (elaborateText p_preempt)) none)) := by
  have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hlabA0 : ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
    rw [haj2.2.2.1 0]
    have hlab0 := (hctlInv 2 0).2.1
    rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hlab0
  have hrelA : ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj2.2.2.2.1 0).trans (hctlInv 2 0).2.2.1
  have hctlLabA0 : ((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj2.2.2.2.2.2.2, List.foldl_nil]
  have hregA : ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
    rw [haj2.2.1 0]
    have hreg0 := (hctlInv 2 0).1
    rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hreg0
  simp only [hregA, hlabA0, hrelA, hctlLabA0, authMsg, ↓reduceIte, Bool.false_and,
    Bool.false_eq_true, joinLabel_zero_zero]

/-- After a send step of context `0` at address `2` the address is `3`. -/
theorem pm_act_send2_pc {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 0).pc = 3 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
    · rw [pm_send2_step_eq hu hpc'] at hexec
      cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 3
      rw [haj.1, hpc']
    · cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inr (Or.inl hpc'))]
      rw [hregA] at hexec
      cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inr (Or.inr hpc'))]
      rw [hregA] at hexec
      cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
        rw [haj.2.1 0, pm_reg_zero hu,
          if_neg (by intro hh; rcases hh with hh | hh | hh <;> omega)]
      rw [hregA] at hexec
      cases hexec
    · cases hexec
    · cases hexec
    · cases hexec

/-- After a send step of context `0` at address `6` the address is `7`. -/
theorem pm_act_send6_pc {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 0).pc = 7 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inr (Or.inl hpc'))]
      rw [hregA] at hexec
      cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inr (Or.inr hpc'))]
      rw [hregA] at hexec
      cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
        rw [haj.2.1 0, pm_reg_zero hu,
          if_neg (by intro hh; rcases hh with hh | hh | hh <;> omega)]
      rw [hregA] at hexec
      cases hexec
    · rw [pm_send6_step_eq hu hpc'] at hexec
      cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 7
      rw [haj.1, hpc']
    · cases hexec
    · cases hexec
    · cases hexec

/-- After a spawn step of context `0` the address is `4`. -/
theorem pm_act_spawn_pc {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.spawn 0 2 0)) true d cell w rd)) v) :
    (v.ctl 0).pc = 4 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
        rw [haj.2.1 0, pm_reg_zero hu, if_pos (Or.inr (Or.inl hpc'))]
      rw [← hregA] at hexec
      cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 4
      rw [haj.1, hpc']
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec

/-- After a send step of context `2` its address is `9`. -/
theorem pm_act_send8_pc2 {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : PmInv u)
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 2).pc = 9 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    have hctlInv := hu.2.2.2.2.2.2.2.2.2.1
    have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pPreempt_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · have hregA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
        rw [haj2.2.1 0]
        have hreg0 := (hctlInv 2 0).1
        rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hreg0
      rw [hregA2] at hexec
      cases hexec
    · have hregA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
        rw [haj2.2.1 0]
        have hreg0 := (hctlInv 2 0).1
        rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hreg0
      rw [hregA2] at hexec
      cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · rw [pm_send8_step_eq hu] at hexec
      cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).pc + 1 = 9
      rw [haj2.1, hpc']
    · cases hexec

end Gabbro.Core.Goal.M1
