module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.Progresses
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
    (∃ l, r = .writeBack l) ∨ ∃ l, r = .drainDev l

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
  rcases hr with ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · simp only [threadSurvEvs,
      hnone (AB.readStep σ evs (.spec c0 pc n cell w sc ds)) (Or.inl rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.noise cell w)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.writeBack l)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.drainDev l)) (Or.inl rfl),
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
      rcases hd with ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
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
      · rcases hhead with rfl | rfl | rfl | rfl | ⟨shp, rfl⟩ | ⟨shp, rfl⟩ | ⟨c₁, d₁, rd₁, rfl, -⟩ |
          ⟨c₁, cell, w, rfl, -⟩ | ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ |
          ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l₁, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · show threadSurvEvs [AB.readStep σ [] (.preempt 0 2 shp)] c =
            threadSurvEvs [AB.readStep σ' [] (.preempt 0 2 shp)] c
          simp only [AB.readStep, hheld2]
        · rfl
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
      · rcases hhead with rfl | rfl | rfl | rfl | ⟨shp, rfl⟩ | ⟨shp, rfl⟩ | ⟨c₁, d₁, rd₁, rfl, -⟩ |
          ⟨c₁, cell, w, rfl, -⟩ | ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ |
          ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l₁, rfl⟩ <;>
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
  by_cases hsmall : (s.ctl 0).pc = 4 ∨ (s.ctl 0).pc = 5 ∨ (s.ctl 0).pc = 6
  · rw [hs.2.2.1 hsmall, hs'.2.2.1 (by rw [← hpc]; exact hsmall)]
  · have hmem := hs.2.1
    rw [hs.2.2.2.2.2.1 (by omega), hs'.2.2.2.2.2.1 (by omega)]

/-- The endedness of context `2` of invariant states is read off the shared address of
    context `0`. -/
theorem pm_ended2_eq_of_pc_eq {s s' : CSys} (hs : PmInv s) (hs' : PmInv s')
    (hpc : (s.ctl 0).pc = (s'.ctl 0).pc) :
    s.ref.ended 2 = s'.ref.ended 2 := by
  by_cases hsmall : (s.ctl 0).pc = 4 ∨ (s.ctl 0).pc = 5 ∨ (s.ctl 0).pc = 6 ∨ (s.ctl 0).pc = 7
  · rw [hs.2.2.2.2.1 hsmall, hs'.2.2.2.2.1 (by rw [← hpc]; exact hsmall)]
  · have hmem := hs.2.1
    rw [hs.2.2.2.1 (by omega), hs'.2.2.2.1 (by omega)]

/-- Context `0` has not ended at an address other than `10`. -/
theorem pm_ended0_of_pc_ne {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc ≠ 10) :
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
    {r : Option Step} {vv : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 2 r vv d cell w rd)) v) :
    u.ref.started 2 = true ∧ u.ref.ended 2 = false := by
  cases hs with
  | act _ _ hstarted hended _ _ => exact ⟨hstarted, hended⟩

/-- An ending step of context `0` at `p_preempt` comes from a started, unended context
    `0`. -/
theorem pm_stop0_started_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h u
      (some (.act 0 (some (.endCtx 0 shp)) true d cell w rd)) v) :
    u.ref.started 0 = true ∧ u.ref.ended 0 = false := by
  cases hs with
  | act _ _ hstarted hended _ _ => exact ⟨hstarted, hended⟩


/-- The spawner of context `2` is context `0` at addresses `4` and later. -/
theorem pm_spawner_of_pc_ge4 {u : CSys} (hu : PmInv u)
    (hpc : (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10) :
    u.ref.spawner 2 = some 0 :=
  hu.2.2.2.2.2.2.2.2.2.2 hpc

/-- The labels `p_preempt` declares are all `0`. -/
theorem pm_labelOfText : ∀ q, labelOfText p_preempt q = 0 := by
  intro q
  simp only [p_preempt, labelOfText_printTextOf pPreempt_declPrintable pPreempt_textOk
    pPreempt_ne]
  simp only [pPreemptD]
  rfl

end Gabbro.Core.Goal.M1
