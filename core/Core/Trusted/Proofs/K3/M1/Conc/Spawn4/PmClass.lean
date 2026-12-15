module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.PmLabels
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ClassRunA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Step classification at `p_preempt` for the ideal construction (assignment
  K3-W6b): from a `PmInv` state, a step of `impl` keeps the invariant, carries
  a classified label (`PmLabels`) and moves the program counters as recorded
  in `PmPcFact`. The preempt step of context `0` stands at address `4` with
  context `2` started and not ended; context `2`'s send and jump keep context
  `0`'s counter, and vice versa.
-/

/-- The program-counter behaviour of a classified step at `p_preempt`. -/
def PmPcFact (u v : CSys) (l : Option (CEv × Bool)) : Prop :=
  (l = some FamB.f1JumpLabel ∧ (((u.ctl 0).pc = 1 ∧ (v.ctl 0).pc = 2) ∨
    ((u.ctl 0).pc = 5 ∧ (v.ctl 0).pc = 6)) ∧ u.ref.started 0 = true ∧
    u.ref.ended 0 = false ∧ (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSendALabel ∧ (u.ctl 0).pc = 2 ∧ (v.ctl 0).pc = 3 ∧
    (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSendBLabel ∧ (u.ctl 0).pc = 6 ∧ (v.ctl 0).pc = 7 ∧
    (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSpawnLabel ∧ (u.ctl 0).pc = 3 ∧ (v.ctl 0).pc = 4 ∧
    (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmPreemptLabel ∧ (u.ctl 0).pc = 4 ∧ (v.ctl 0).pc = 5 ∧
    u.ref.started 2 = true ∧ u.ref.ended 2 = false ∧ (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmEnd0Label ∧ (u.ctl 0).pc = 7 ∧ (v.ctl 0).pc = 7 ∧
    u.ref.started 0 = true ∧ u.ref.ended 0 = false ∧ (v.ctl 2).pc = (u.ctl 2).pc) ∨
  (l = some pmSendCLabel ∧ (u.ctl 2).pc = 8 ∧ (v.ctl 2).pc = 9 ∧
    u.ref.started 2 = true ∧ u.ref.ended 2 = false ∧ (v.ctl 0).pc = (u.ctl 0).pc) ∨
  (l = some pmJump2Label ∧ (u.ctl 2).pc = 9 ∧ (v.ctl 2).pc = 8 ∧
    u.ref.started 2 = true ∧ u.ref.ended 2 = false ∧ (v.ctl 0).pc = (u.ctl 0).pc) ∨
  (∃ c m, l = some (.env (.recv c m), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (l = some (.env .crash, false) ∧ (v.ctl 0).pc = 1 ∧ (v.ctl 2).pc = 8) ∨
  (∃ x, l = some (.env (.writeBack x), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (∃ c pc n sc ds, l = some (.spec c pc n 0 0 sc ds, false) ∧
    ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  ∃ cell w, l = some (FamB.f1NoiseLabel cell w) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc

/-- Step classification of `impl` at `p_preempt` from an invariant state. -/
theorem implStep_pm_class {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : PmInv u)
    {l : Option (CEv × Bool)} {v : CSys} (hstep : (impl M p_preempt h).step u l v) :
    PmInv v ∧ PmLabelForm l ∧ PmPcFact u v l := by
  obtain ⟨e', w, hcstep, hl⟩ := hstep
  set hw' : Hw := { h with isolated := fun _ => false, wall := w } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  rw [pPreempt_code_of hE] at hcstep
  obtain ⟨hinv, hform, -⟩ := cstep_pm_class hf' hc' hu hcstep
  obtain ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv,
    hspw⟩ := hu
  have hu' : PmInv u :=
    ⟨href, hpcDisj, hstF, hendT, hendF, hstT, hend0d, hpc2d, hpcOther, hctlInv, hspw⟩
  have haj0 := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj0.2.2.2.2.2.2, List.foldl_nil]
  have hregA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 =
      if (u.ctl 0).pc = 2 ∨ (u.ctl 0).pc = 3 ∨ (u.ctl 0).pc = 4 then 2 else 0 := by
    rw [haj0.2.1 0]
    have hreg := pm_reg_zero hu'
    rw [hreg]
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 =
      if (u.ctl 0).pc = 5 then 1 <<< 64 else 0 := by
    rw [haj0.2.2.1 0]
    have hlab := pm_lab_zero hu'
    rw [hlab]
  have hrelA0 : ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 = false :=
    (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hctlLabA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj2.2.2.2.2.2.2, List.foldl_nil]
  have hlabel : PmLabelForm l := by
    rcases hform with ⟨d, cell, wt, he', hpc⟩ | ⟨d, cell, wt, he', hpc⟩ |
      ⟨d, cell, wt, he', hpc⟩ | ⟨d, cell, wt, he', hpc, -⟩ |
      ⟨d, cell, wt, he', hpc, -, -⟩ | ⟨d, cell, wt, he', hpc⟩ |
      ⟨d, cell, wt, he', hpc⟩ | ⟨d, cell, wt, he', hpc⟩ |
      ⟨c, m, he', hc0, -, -⟩ | he' | ⟨x, he'⟩ | ⟨c, pc, n, cell, wt, sc, ds, he', hcc⟩ |
      ⟨cell, wt, he'⟩
    · apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 0 none false d cell wt false) = false := by
        rcases hpc with h1 | h1
        · have hinstr1 : (M.code p_preempt).instr (u.ctl 0).pc =
              some (.const 0 2) := by
            rw [pPreempt_code_of hE, pPreempt_instr]
            simp only [h1, ↓reduceIte]
          simp only [readsOthers, hinstr1]
        · have hinstr1 : (M.code p_preempt).instr (u.ctl 0).pc =
              some (.const 0 0) := by
            rw [pPreempt_code_of hE, pPreempt_instr]
            simp only [h1, show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
              show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
          simp only [readsOthers, hinstr1]
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel, hro]
    · apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d cell wt false) =
          false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
        pmSendALabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell wt false) =
          false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
        pmSendBLabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 0 (some (.spawn 0 2 0)) true d cell wt false) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
        pmSpawnLabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 0 (some (.preempt 0 2)) true d cell wt false) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
        pmPreemptLabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 0 (some (.endCtx 0)) true d cell wt false) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
        pmEnd0Label, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d cell wt false) =
          false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
        pmSendCLabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u
          (.act 2 none false d cell wt false) = false := by
        have hinstr1 : (M.code p_preempt).instr (u.ctl 2).pc =
            some (.jump 8) := by
          rw [pPreempt_code_of hE, pPreempt_instr]
          simp only [hpc, show ¬ ((9 : Nat) = 1) by omega, show ¬ ((9 : Nat) = 2) by omega,
            show ¬ ((9 : Nat) = 3) by omega, show ¬ ((9 : Nat) = 4) by omega,
            show ¬ ((9 : Nat) = 5) by omega, show ¬ ((9 : Nat) = 6) by omega,
            show ¬ ((9 : Nat) = 7) by omega, show ¬ ((9 : Nat) = 8) by omega, ↓reduceIte]
        simp only [readsOthers, hinstr1]
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_none, pmJump2Label, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨c, m, ?_, hc0⟩
      have hro : readsOthers (M.code p_preempt) u (.env (.recv c m)) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_preempt) u (.env .crash) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨x, ?_⟩
      have hro : readsOthers (M.code p_preempt) u (.env (.writeBack x)) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨c, pc, n, sc, ds, ?_, hcc⟩
      have hro : readsOthers (M.code p_preempt) u (.spec c pc n cell wt sc ds) =
          false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      refine ⟨cell, wt, ?_⟩
      have hro : readsOthers (M.code p_preempt) u (.noise cell wt) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, FamB.f1NoiseLabel, hro]
  have hpcfact : PmPcFact u v l := by
    cases hcstep with
    | act hfin hout hstarted hended hinstr hexec =>
      rcases pm_ctx_started hu' hstarted with rfl | rfl
      · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
          ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
          pPreempt_instr_cases _ _ hinstr
        · -- const at 1
          cases hexec
          have hvpc : ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) 0).pc = 2 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 2
            rw [haj0.1, hpc]
          have hvpc2 : ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 2
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hro : ∀ d cell wt, readsOthers (M.code p_preempt) u
              (.act 0 none false d cell wt false) = false := by
            intro d cell wt
            have hinstr1 : (M.code p_preempt).instr (u.ctl 0).pc =
                some (.const 0 2) := by
              rw [pPreempt_code_of hE, pPreempt_instr]
              simp only [hpc, ↓reduceIte]
            simp only [readsOthers, hinstr1]
          have hlab : l = some FamB.f1JumpLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel,
              visibleTo, Instr.readsArrival]
            rw [hro]
          apply Or.inl
          exact ⟨hlab, Or.inl ⟨hpc, hvpc⟩, hstarted, hended, hvpc2⟩
        · -- send at 2
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc =
              3 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 3
            rw [haj0.1, hpc]
          have hvpc2 : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
            rw [hregA0, if_pos (Or.inl hpc)]
          have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
            rw [hlabA0, if_neg (show ¬ (u.ctl 0).pc = 5 by omega)]
          have hlab : l = some pmSendALabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              pmSendALabel, readsOthers]
            simp only [hregA, hlabA, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc, hvpc2⟩
        · -- spawn at 3
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc =
              4 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 4
            rw [haj0.1, hpc]
          have hvpc2 : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
            rw [hregA0, if_pos (Or.inr (Or.inl hpc))]
          have hlab : l = some pmSpawnLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              pmSpawnLabel, readsOthers]
            simp only [hregA, visibleTo, Instr.readsArrival]
          apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc, hvpc2⟩
        · -- preempt at 4
          cases hexec
          have hvpc : ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
                (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
                (joinLabel (1 <<< 64)
                  ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next) 0).pc
              = 5 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 5
            rw [haj0.1, hpc]
          have hvpc2 : ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0
                (distinct (u.ref.held (((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0))).length
                (joinLabel (1 <<< 64)
                  ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab)).next) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
            rw [hregA0, if_pos (Or.inr (Or.inr hpc))]
          have hlab : l = some pmPreemptLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              pmPreemptLabel, readsOthers]
            simp only [hregA, visibleTo, Instr.readsArrival]
          have hst2 : u.ref.started 2 = true := hstT (Or.inl hpc)
          have hend2 : u.ref.ended 2 = false := hendF (Or.inr (Or.inr (Or.inr hpc)))
          apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc, hst2, hend2, hvpc2⟩
        · -- const at 5
          cases hexec
          have hvpc : ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) 0).pc = 6 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 6
            rw [haj0.1, hpc]
          have hvpc2 : ((upd u.ctl 0
              (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 0
                ((u.ctl 0).atJoin (elaborateText p_preempt)).ctlLab).next) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hro : ∀ d cell wt, readsOthers (M.code p_preempt) u
              (.act 0 none false d cell wt false) = false := by
            intro d cell wt
            have hinstr1 : (M.code p_preempt).instr (u.ctl 0).pc =
                some (.const 0 0) := by
              rw [pPreempt_code_of hE, pPreempt_instr]
              simp only [hpc, show ¬ ((5 : Nat) = 1) by omega,
                show ¬ ((5 : Nat) = 2) by omega, show ¬ ((5 : Nat) = 3) by omega,
                show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
            simp only [readsOthers, hinstr1]
          have hlab : l = some FamB.f1JumpLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel,
              visibleTo, Instr.readsArrival]
            rw [hro]
          apply Or.inl
          exact ⟨hlab, Or.inr ⟨hpc, hvpc⟩, hstarted, hended, hvpc2⟩
        · -- send at 6
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc =
              7 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = 7
            rw [haj0.1, hpc]
          have hvpc2 : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
            rw [hregA0, if_neg (by intro hh; rcases hh with hh | hh | hh <;> omega)]
          have hlabA : ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
            rw [hlabA0, if_neg (show ¬ (u.ctl 0).pc = 5 by omega)]
          have hlab : l = some pmSendBLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              pmSendBLabel, readsOthers]
            simp only [hregA, hlabA, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc, hvpc2⟩
        · -- stop at 7 for context 0
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt))) 0).pc =
              7 := by
            simp only [upd, ↓reduceIte]
            exact haj0.1.trans hpc
          have hvpc2 : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt))) 2).pc =
              (u.ctl 2).pc := by
            simp only [upd, show ¬ ((2 : Ctx) = 0) by decide, ↓reduceIte]
          have hlab : l = some pmEnd0Label := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              pmEnd0Label, readsOthers]
            simp only [visibleTo, Instr.readsArrival]
          apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc, hstarted, hended, hvpc2⟩
        · exfalso
          rcases hpcDisj with h' | h' | h' | h' | h' | h' | h' <;> omega
        · exfalso
          rcases hpcDisj with h' | h' | h' | h' | h' | h' | h' <;> omega
      · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
          ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
          pPreempt_instr_cases _ _ hinstr
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · exfalso
          rcases hpc2d with h' | h' <;> omega
        · -- send at 8 for context 2
          cases hexec
          have hvpc : ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 2).pc =
              9 := by
            rw [updAtSelf]
            show ((u.ctl 2).atJoin (elaborateText p_preempt)).pc + 1 = 9
            rw [haj2.1, hpc]
          have hvpc0 : ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc =
              (u.ctl 0).pc := by
            simp only [upd, show ¬ ((0 : Ctx) = 2) by decide, ↓reduceIte]
          have hregA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).reg 0 = 0 := by
            rw [haj2.2.1 0]
            have hreg0 := (hctlInv 2 0).1
            rw [if_neg (by intro hh; exact absurd hh.1 (show (2 : Ctx) ≠ 0 by decide))] at hreg0
            exact hreg0
          have hlabA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
            rw [haj2.2.2.1 0]
            have hlab0 := (hctlInv 2 0).2.1
            rw [if_neg (by intro hh; exact absurd hh.1 (show (2 : Ctx) ≠ 0 by decide))] at hlab0
            exact hlab0
          have hrelA2 : ((u.ctl 2).atJoin (elaborateText p_preempt)).rel 0 = false :=
            (haj2.2.2.2.1 0).trans (hctlInv 2 0).2.2.1
          have hlab : l = some pmSendCLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              pmSendCLabel, readsOthers]
            simp only [hregA2, hlabA2, hrelA2, hctlLabA2]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
          apply Or.inl
          exact ⟨hlab, hpc, hvpc, hstarted, hended, hvpc0⟩
        · -- jump at 9 for context 2
          cases hexec
          have hvpc : ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
              with pc := 8 }) 2).pc = 8) := by
            rw [updAtSelf]
          have hvpc0 : ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
              with pc := 8 }) 0).pc = (u.ctl 0).pc) := by
            simp only [upd, show ¬ ((0 : Ctx) = 2) by decide, ↓reduceIte]
          have hro : ∀ d cell wt, readsOthers (M.code p_preempt) u
              (.act 2 none false d cell wt false) = false := by
            intro d cell wt
            have hinstr1 : (M.code p_preempt).instr (u.ctl 2).pc =
                some (.jump 8) := by
              rw [pPreempt_code_of hE, pPreempt_instr]
              simp only [hpc, show ¬ ((9 : Nat) = 1) by omega,
                show ¬ ((9 : Nat) = 2) by omega, show ¬ ((9 : Nat) = 3) by omega,
                show ¬ ((9 : Nat) = 4) by omega, show ¬ ((9 : Nat) = 5) by omega,
                show ¬ ((9 : Nat) = 6) by omega, show ¬ ((9 : Nat) = 7) by omega,
                show ¬ ((9 : Nat) = 8) by omega, ↓reduceIte]
            simp only [readsOthers, hinstr1]
          have hlab : l = some pmJump2Label := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_none, pmJump2Label,
              visibleTo, Instr.readsArrival]
            rw [hro]
          apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
          apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc, hstarted, hended, hvpc0⟩
    | env hfin houtStep =>
      rcases pm_outside_class hf' hu' houtStep with (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨x, rfl⟩)
      · have hlab : l = some (.env (.recv c m), false) := by
          rw [hl]
          exact rfl
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
        apply Or.inr; apply Or.inr; apply Or.inl
        refine ⟨c, m, hlab, ?_⟩
        intro c'
        show ((afterOutside (elaborateText p_preempt) (.recv c m) u.ctl) c').pc =
          (u.ctl c').pc
        simp only [afterOutside]
      · have hlab : l = some (.env .crash, false) := by
          rw [hl]
          exact rfl
        have hpc0 : ((Ctl.init (elaborateText p_preempt)) 0).pc = 1 := by
          simp only [Ctl.init, pPreempt_entry_all,
            show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
        have hpc2' : ((Ctl.init (elaborateText p_preempt)) 2).pc = 8 := by
          simp only [Ctl.init, pPreempt_entry_all, ↓reduceIte]
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        exact ⟨hlab, hpc0, hpc2'⟩
      · have hlab : l = some (.env (.writeBack x), false) := by
          rw [hl]
          exact rfl
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        refine ⟨x, hlab, ?_⟩
        intro c'
        show ((afterOutside (elaborateText p_preempt) (.writeBack x) u.ctl) c').pc =
          (u.ctl c').pc
        simp only [afterOutside]
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      rename_i cs pcs ns ws dss scs
      have hro : readsOthers (M.code p_preempt) u
          (.spec cs pcs ns (hw'.timingCell (u.ref.dom cs)) ws scs dss) = false := rfl
      have hlab : l = some (.spec cs pcs ns 0 0 scs dss, false) := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, hro]
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨cs, pcs, ns, scs, dss, hlab, ?_⟩
      intro c'
      rfl
    | noise hfin htouches =>
      rename_i celln wn
      have hlab : l = some (FamB.f1NoiseLabel celln wn) := by
        rw [hl]
        exact rfl
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      refine ⟨celln, wn, hlab, ?_⟩
      intro c'
      rfl
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc'] at hcpu
      cases hcpu
  exact ⟨hinv, hlabel, hpcfact⟩

end Gabbro.Core.Goal.M1
