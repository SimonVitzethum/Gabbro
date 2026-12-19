module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Progresses
public import Core.Trusted.Proofs.K3.A.PortableA
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Portability over machine A at `p_spawnjoin` (assignment K3-W6): every run of A under one
  hardware choice satisfying its rows replays under every other such choice agreeing on the
  rows named in the goal conjunct (on crashes in particular, which `p_spawnjoin` reads), with
  the same threads untimed. The replay keeps the acting steps (their ticks and touches ride
  along with the new durations and touches), answers and crashes, and drops transient runs,
  noise and write-backs; the address of context `0` and the started and ended flags of
  context `1` agree throughout.
-/

/-- A reference step a replay of `p_spawnjoin` drops: a transient run of any context, noise,
    or a write-back. -/
def SjDropStep (r : Step) : Prop :=
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds) ∨ (∃ cell w, r = .noise cell w) ∨
    ∃ l, r = .writeBack l

/-- Correspondence of the steps of a replayed run of `p_spawnjoin`: dropped steps are gone,
    kept steps are kept (ticks up to duration, touches up to cell and value). -/
inductive SjCorrSteps : List Step → List Step → Prop where
  | nil : SjCorrSteps [] []
  | drop {r : Step} {rs rs' : List Step} (hd : SjDropStep r) (h : SjCorrSteps rs rs') :
      SjCorrSteps (r :: rs) rs'
  | keep {r r' : Step} {rs rs' : List Step} (hk : KeepStep r r') (h : SjCorrSteps rs rs') :
      SjCorrSteps (r :: rs) (r' :: rs')

/-- Correspondence appends. -/
theorem SjCorrSteps.append {rs1 rs2 rs1' rs2' : List Step}
    (h1 : SjCorrSteps rs1 rs1') (h2 : SjCorrSteps rs2 rs2') :
    SjCorrSteps (rs1 ++ rs2) (rs1' ++ rs2') := by
  induction h1 with
  | nil => exact h2
  | drop hd _ ih => exact SjCorrSteps.drop hd ih
  | keep hk _ ih => exact SjCorrSteps.keep hk ih

/-- Reading a dropped step of `p_spawnjoin` survives nowhere. -/
theorem threadSurv_readStep_drop_sj {r : Step} (hr : SjDropStep r)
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

/-- Corresponding runs of `p_spawnjoin` read the same surviving events in every thread. -/
theorem threadSurv_corr_sj {rs rs' : List Step} (hcorr : SjCorrSteps rs rs') :
    ∀ (σ σ' : State) (c : Ctx), (∀ st ∈ rs, SjAllowedStep st) →
      (∀ st ∈ rs', SjAllowedStep st) →
      threadSurvEvs (AB.readRun σ [] rs) c = threadSurvEvs (AB.readRun σ' [] rs') c := by
  induction hcorr with
  | nil =>
    intro σ σ' c _ _
    rfl
  | drop hd _ ih =>
    rename_i r rs0 rs0' hcorr0
    intro σ σ' c hallow0 hallow0'
    have htail : ∀ st ∈ rs0, SjAllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact sj_readRun_append_allowed htail
    rw [h1, threadSurvEvs_append, threadSurv_readStep_drop_sj hd, List.nil_append]
    exact ih (r.apply σ) σ' c htail hallow0'
  | keep hk _ ih =>
    rename_i r r' rs0 rs0' hcorr0
    intro σ σ' c hallow0 hallow0'
    have htail : ∀ st ∈ rs0, SjAllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have htail' : ∀ st ∈ rs0', SjAllowedStep st :=
      fun st hst => hallow0' st (List.mem_cons_of_mem _ hst)
    have hhead : SjAllowedStep r := hallow0 r List.mem_cons_self
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact sj_readRun_append_allowed htail
    have h1' : AB.readRun σ' [] (r' :: rs0') =
        [AB.readStep σ' [] r'] ++ AB.readRun (r'.apply σ') [] rs0' := by
      simp only [AB.readRun, List.nil_append]
      exact sj_readRun_append_allowed htail'
    have hsurvHead : threadSurvEvs [AB.readStep σ [] r] c =
        threadSurvEvs [AB.readStep σ' [] r'] c := by
      rcases hk with rfl | ⟨c0, d, d', rd, rfl, rfl⟩ | ⟨c0, x, y, x', y', rfl, rfl⟩
      · rw [sj_readStep_eq_of_allowed hhead σ σ' [] []]
      · exact threadSurv_readStep_tick
      · rw [threadSurv_readStep_touch, threadSurv_readStep_touch]
    rw [h1, h1', threadSurvEvs_append, threadSurvEvs_append, hsurvHead,
      ih (r.apply σ) (r'.apply σ') c htail htail']

/-- The startedness of context `1` of invariant states is read off the shared address of
    context `0`. -/
theorem sj_started1_eq_of_pc_eq {s s' : CSys} (hs : SjInv s) (hs' : SjInv s')
    (hpc : (s.ctl 0).pc = (s'.ctl 0).pc) :
    s.ref.started 1 = s'.ref.started 1 := by
  by_cases hsmall : (s.ctl 0).pc = 4 ∨ (s.ctl 0).pc = 5 ∨ (s.ctl 0).pc = 6
  · rw [hs.2.2.1 hsmall, hs'.2.2.1 (by rw [← hpc]; exact hsmall)]
  · have hmem := hs.2.1
    rw [hs.2.2.2.2.1 (by omega), hs'.2.2.2.2.1 (by omega)]

/-- A control-only acting step of context `0` keeps the endedness of context `1`. -/
theorem sj_act_none_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 none false d cell w rd)) v) :
    v.ref.ended 1 = u.ref.ended 1 := by
  cases hs with
  | act _ _ _ _ _ hexec =>
    cases hexec <;> rfl

/-- An ending step of context `1` at `p_spawnjoin` comes from a started, unended context
    `1`. -/
theorem sj_stop_started_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 1 (some (.endCtx 1 shp)) true d cell w rd)) v) :
    u.ref.started 1 = true ∧ u.ref.ended 1 = false := by
  cases hs with
  | act _ _ hstarted hended _ _ => exact ⟨hstarted, hended⟩

/-- The send step emitted at context `0` of `p_spawnjoin` in the form the execution rule
    produces. -/
theorem sj_send_step_eq {u : CSys} (hu : SjInv u) (hpcne : (u.ctl 0).pc ≠ 4) :
    (some (.send 0 ⟨1, 0, 1⟩ 0 false none) : Option Step) =
      some (.send 0 ⟨((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0,
        joinLabel (joinLabel (joinLabel 0
          (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
          (if false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 then 0
           else ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0))
        (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab),
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) none)) := by
  have haj := ctl_atJoin_fields (hu.2.2.2.2.2.2.2 0 0).2.2.2.2.2.2.2.2
    (elaborateText p_spawnjoin)
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0 = 0 :=
    (haj.2.2.1 0).trans (hu.2.2.2.2.2.2.2 0 0).2.1
  have hrelA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
    (haj.2.2.2.1 0).trans (hu.2.2.2.2.2.2.2 0 0).2.2.1
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
    have hreg := sj_reg_zero hu
    rw [if_neg hpcne] at hreg
    exact (haj.2.1 0).trans hreg
  simp only [hregA, hlabA0, hrelA, hctlLabA0, authMsg, ↓reduceIte, Bool.false_and,
    Bool.false_eq_true, joinLabel_zero_zero]

/-- After a send step of context `0` the address is the next one and context `1` is as ended
    as before. -/
theorem sj_act_send_pc_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u)
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧ v.ref.ended 1 = u.ref.ended 1 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2.2.2.2.2 0 0
    have haj := ctl_atJoin_fields hctl0 (elaborateText p_spawnjoin)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pSpawnJoin_instr_cases _ _ hinstr
    · cases hexec
    · rw [sj_send_step_eq hu (by omega)] at hexec
      cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec
    · rw [sj_send_step_eq hu (by omega)] at hexec
      cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec
    · rw [sj_send_step_eq hu (by omega)] at hexec
      cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec
    · cases hexec
    · rw [sj_send_step_eq hu (by omega)] at hexec
      cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec

/-- After a spawn step of context `0` the address is `7` and context `1` is as ended as
    before. -/
theorem sj_act_spawn_pc_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u)
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 (some (.spawn 0 1 0)) true d cell w rd)) v) :
    (v.ctl 0).pc = 7 ∧ v.ref.ended 1 = u.ref.ended 1 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2.2.2.2.2 0 0
    have haj := ctl_atJoin_fields hctl0 (elaborateText p_spawnjoin)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pSpawnJoin_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · have hpcne : (u.ctl 0).pc ≠ 4 := by omega
      have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
        have hreg := sj_reg_zero hu
        rw [if_neg hpcne] at hreg
        exact (haj.2.1 0).trans hreg
      rw [← hregA] at hexec
      cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 7
      rw [haj.1, hpc']
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec

/-- After the ending step of context `1` the address of context `0` is unchanged and context
    `1` has ended. -/
theorem sj_act_stop_pc_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u)
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 1 (some (.endCtx 1 shp)) true d cell w rd)) v) :
    (v.ctl 0).pc = (u.ctl 0).pc ∧ v.ref.ended 1 = true := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pSpawnJoin_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
      refine ⟨?_, ?_⟩
      · simp only [upd, show ¬ ((0 : Ctx) = 1) from Nat.zero_ne_one, ↓reduceIte]
      · show upd u.ref.ended 1 true 1 = true
        rw [updAtSelf]
    · cases hexec
    · cases hexec


end Gabbro.Core.Goal.M1
