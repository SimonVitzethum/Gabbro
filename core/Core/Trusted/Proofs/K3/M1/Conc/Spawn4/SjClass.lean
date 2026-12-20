module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.SjLabels
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.ClassRunA
public import Core.Trusted.Proofs.K3.Goal.Ac.BookA
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Step classification at `p_spawnjoin` for the ideal construction (assignment
  K3-W6b): from an `SjInv` state, a step of `impl` keeps the invariant, carries
  a classified label (`SjLabels`) and moves the program counters as recorded in
  `SjPcFact`. Context `1` is done in every invariant state (its only step is
  the visible stop); context `0` is done exactly at the addresses whose next
  instruction is visible, and not done at the two jumps.
-/

/-- The program-counter behaviour of a classified step at `p_spawnjoin`. -/
def SjPcFact (u v : CSys) (l : Option (CEv × Bool)) : Prop :=
  (l = some FamB.f1JumpLabel ∧ ((u.ctl 0).pc = 4 ∧ (v.ctl 0).pc = 5 ∨
    (u.ctl 0).pc = 10 ∧ (v.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 ∧ (v.ctl 0).pc = 12)) ∨
  (l = some sjSendLabel ∧ ((u.ctl 0).pc = 5 ∧ (v.ctl 0).pc = 6 ∨
    (u.ctl 0).pc = 7 ∧ (v.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∧ (v.ctl 0).pc = 10 ∨
    (u.ctl 0).pc = 12 ∧ (v.ctl 0).pc = 13)) ∨
  (l = some sjSpawnLabel ∧ (u.ctl 0).pc = 6 ∧ (v.ctl 0).pc = 7) ∨
  (l = some sjJoinLabel ∧ (u.ctl 0).pc = 8 ∧ (v.ctl 0).pc = 9) ∨
  (l = some sjEndLabel ∧ u.ref.started 1 = true ∧ u.ref.ended 1 = false ∧
    (v.ctl 0).pc = (u.ctl 0).pc ∧ (v.ctl 1).pc = 11) ∨
  (∃ c m, l = some (.env (.recv c m), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (l = some (.env .crash, false) ∧ (v.ctl 0).pc = 4 ∧ (v.ctl 1).pc = 11) ∨
  (∃ x, l = some (.env (.writeBack x), false) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  (∃ c pc n sc ds, l = some (.spec c pc n 0 0 sc ds, false) ∧
    ∀ c', (v.ctl c').pc = (u.ctl c').pc) ∨
  ∃ cell w, l = some (FamB.f1NoiseLabel cell w) ∧ ∀ c', (v.ctl c').pc = (u.ctl c').pc

/-- Step classification of `impl` at `p_spawnjoin` from an invariant state. -/
theorem implStep_sj_class {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : SjInv u)
    {l : Option (CEv × Bool)} {v : CSys} (hstep : (impl M p_spawnjoin h).step u l v) :
    SjInv v ∧ SjLabelForm l ∧ SjPcFact u v l := by
  obtain ⟨e', w, hcstep, hl⟩ := hstep
  set hw' : Hw := { h with isolated := fun _ => false, wall := w } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  rw [pSpawnJoin_code_of hE] at hcstep
  obtain ⟨hinv, hform, -⟩ := cstep_sj_class hf' hc' hu hcstep
  obtain ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩ := hu
  have hu' : SjInv u := ⟨href, hpcDisj, hcorr1, hcorr2, hcorr3, hpc1, hpcOther, hctlInv⟩
  have haj0 := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hlabA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0 = 0 :=
    (haj0.2.2.1 0).trans (hctlInv 0 0).2.1
  have hctlLabA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj0.2.2.2.2.2.2, List.foldl_nil]
  have hregA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 =
      if (u.ctl 0).pc = 4 then 0 else 1 := by
    rw [haj0.2.1 0]
    have hreg := sj_reg_zero hu'
    rw [hreg]
  have hrelA0 : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 = false :=
    (haj0.2.2.2.1 0).trans (hctlInv 0 0).2.2.1
  have hlabel : SjLabelForm l := by
    rcases hform with ⟨d, cell, wt, he', hpc⟩ | ⟨d, cell, wt, he', hpc⟩ |
      ⟨d, cell, wt, he', hpc, -⟩ | ⟨d, cell, wt, he', hpc, -⟩ | ⟨d, cell, wt, shp, he', hpc⟩ |
      ⟨c, m, he', hc0, -, -⟩ | he' | ⟨x, he'⟩ | ⟨c, pc, n, cell, wt, sc, ds, he', hcc⟩ |
      ⟨cell, wt, he'⟩
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_spawnjoin) u
          (.act 0 none false d cell wt false) = false := by
        rcases hpc with h1 | h1 | h1
        · have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc =
              some (.const 0 1) := by
            rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
            simp only [h1, ↓reduceIte]
          simp only [readsOthers, hinstr1]
        · have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc =
              some (.jump 12) := by
            rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
            simp only [h1, show ¬ ((10 : Nat) = 4) by omega, show ¬ ((10 : Nat) = 5) by omega,
              show ¬ ((10 : Nat) = 6) by omega, show ¬ ((10 : Nat) = 7) by omega,
              show ¬ ((10 : Nat) = 8) by omega, show ¬ ((10 : Nat) = 9) by omega, ↓reduceIte]
          simp only [readsOthers, hinstr1]
        · have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc =
              some (.jump 12) := by
            rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
            simp only [h1, show ¬ ((13 : Nat) = 4) by omega, show ¬ ((13 : Nat) = 5) by omega,
              show ¬ ((13 : Nat) = 6) by omega, show ¬ ((13 : Nat) = 7) by omega,
              show ¬ ((13 : Nat) = 8) by omega, show ¬ ((13 : Nat) = 9) by omega,
              show ¬ ((13 : Nat) = 10) by omega, show ¬ ((13 : Nat) = 11) by omega,
              show ¬ ((13 : Nat) = 12) by omega, ↓reduceIte]
          simp only [readsOthers, hinstr1]
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel, hro]
    · apply Or.inl
      have hro : readsOthers (M.code p_spawnjoin) u
          (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d cell wt false) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sjSendLabel, hro]
    · apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_spawnjoin) u
          (.act 0 (some (.spawn 0 1 0)) true d cell wt false) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sjSpawnLabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inl
      have hro : readsOthers (M.code p_spawnjoin) u
          (.act 0 (some (.join 0 1)) true d cell wt false) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sjJoinLabel, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      have hbook1 : Gabbro.Core.Goal.M1.Ac.CtlBook (u.ctl 1) := by
        refine ⟨fun r => (hctlInv 1 r).2.1, fun r => (hctlInv 1 r).2.2.2.2.2.1,
          fun r => (hctlInv 1 r).2.2.2.2.2.2.1, fun r => (hctlInv 1 r).2.2.1, ?_,
          fun r _ => (hctlInv 1 r).2.2.2.2.1, ?_⟩
        · intro e he
          rw [(hctlInv 1 0).2.2.2.2.2.2.2.2] at he
          cases he
        · intro m hm
          rw [(hctlInv 1 1).2.2.2.2.1] at hm
          cases hm
      have hshp0 : shp = 0 := by
        have h1 : shp = ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).ctlLab := by
          induction hcstep with
          | act hfin hout hstarted hended hinstr hexec =>
            simp only [Option.some.injEq, CEv.act.injEq] at he'
            obtain ⟨hc1eq, hr, -⟩ := he'
            subst hc1eq
            rw [hpc1, pSpawnJoin_instr] at hinstr
            simp only [show ¬ ((11 : Nat) = 4) by omega, show ¬ ((11 : Nat) = 5) by omega,
              show ¬ ((11 : Nat) = 6) by omega, show ¬ ((11 : Nat) = 7) by omega,
              show ¬ ((11 : Nat) = 8) by omega, show ¬ ((11 : Nat) = 9) by omega,
              show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
            subst hinstr
            cases hexec
            injection hr with hr2
            simp only [Step.endCtx.injEq] at hr2
            exact hr2.2.symm
          | env ho =>
            simp only [Option.some.injEq, reduceCtorEq] at he'
          | spec =>
            simp only [Option.some.injEq, reduceCtorEq] at he'
          | noise =>
            simp only [Option.some.injEq, reduceCtorEq] at he'
          | glitch =>
            simp only [Option.some.injEq, reduceCtorEq] at he'
        rw [h1]
        exact Gabbro.Core.Goal.M1.Ac.ctlLab_atJoin_zero hbook1
      have hro : readsOthers (M.code p_spawnjoin) u
          (.act 1 (some (.endCtx 1 shp)) true d cell wt false) = false := rfl
      rw [hshp0] at hro
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sjEndLabel, hro, hshp0]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨c, m, ?_, hc0⟩
      have hro : readsOthers (M.code p_spawnjoin) u (.env (.recv c m)) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inl
      have hro : readsOthers (M.code p_spawnjoin) u (.env .crash) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inl
      refine ⟨x, ?_⟩
      have hro : readsOthers (M.code p_spawnjoin) u (.env (.writeBack x)) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨c, pc, n, sc, ds, ?_, hcc⟩
      have hro : readsOthers (M.code p_spawnjoin) u (.spec c pc n cell wt sc ds) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, hro]
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr
      refine ⟨cell, wt, ?_⟩
      have hro : readsOthers (M.code p_spawnjoin) u (.noise cell wt) = false := rfl
      rw [hl, he']
      simp only [Option.map_some, CEv.untimed, FamB.f1NoiseLabel, hro]
  have hpcfact : SjPcFact u v l := by
    cases hcstep with
    | act hfin hout hstarted hended hinstr hexec =>
      rcases sj_ctx_started hu' hstarted with rfl | rfl
      · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
          ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
          pSpawnJoin_instr_cases _ _ hinstr
        · -- const at 1
          cases hexec
          have hvpc : ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
              ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc = 5 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 5
            rw [haj0.1, hpc]
          have hro : ∀ d cell wt, readsOthers (M.code p_spawnjoin) u
              (.act 0 none false d cell wt false) = false := by
            intro d cell wt
            have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc = some (.const 0 1) := by
              rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
              simp only [hpc, ↓reduceIte]
            simp only [readsOthers, hinstr1]
          have hlab : l = some FamB.f1JumpLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel,
              visibleTo, Instr.readsArrival]
            rw [hro]
          exact Or.inl ⟨hlab, Or.inl ⟨hpc, hvpc⟩⟩
        · -- send at 2
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc =
              6 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 6
            rw [haj0.1, hpc]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
            rw [hregA0]; simp only [hpc, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
          have hlab : l = some sjSendLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              sjSendLabel, readsOthers]
            simp only [hregA, hlabA0, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inl
          exact ⟨hlab, Or.inl ⟨hpc, hvpc⟩⟩
        · -- spawn at 3
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc =
              7 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 7
            rw [haj0.1, hpc]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
            rw [hregA0]; simp only [hpc, show ¬ ((6 : Nat) = 4) by omega, ↓reduceIte]
          have hlab : l = some sjSpawnLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              sjSpawnLabel, readsOthers]
            simp only [hregA, visibleTo, Instr.readsArrival]
          apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc⟩
        · -- send at 4
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc =
              8 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 8
            rw [haj0.1, hpc]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
            rw [hregA0]; simp only [hpc, show ¬ ((7 : Nat) = 4) by omega, ↓reduceIte]
          have hlab : l = some sjSendLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              sjSendLabel, readsOthers]
            simp only [hregA, hlabA0, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inl
          exact ⟨hlab, Or.inr (Or.inl ⟨hpc, hvpc⟩)⟩
        · -- join at 5
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc =
              9 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 9
            rw [haj0.1, hpc]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
            rw [hregA0]; simp only [hpc, show ¬ ((8 : Nat) = 4) by omega, ↓reduceIte]
          have hlab : l = some sjJoinLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              sjJoinLabel, readsOthers]
            simp only [hregA, visibleTo, Instr.readsArrival]
          apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨hlab, hpc, hvpc⟩
        · -- send at 6
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc =
              10 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 10
            rw [haj0.1, hpc]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
            rw [hregA0]; simp only [hpc, show ¬ ((9 : Nat) = 4) by omega, ↓reduceIte]
          have hlab : l = some sjSendLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              sjSendLabel, readsOthers]
            simp only [hregA, hlabA0, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inl
          exact ⟨hlab, Or.inr (Or.inr (Or.inl ⟨hpc, hvpc⟩))⟩
        · -- jump at 7
          cases hexec
          have hvpc : ((upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
              with pc := 12 }) 0).pc = 12) := by
            rw [updAtSelf]
          have hro : ∀ d cell wt, readsOthers (M.code p_spawnjoin) u
              (.act 0 none false d cell wt false) = false := by
            intro d cell wt
            have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc = some (.jump 12) := by
              rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
              simp only [hpc, show ¬ ((10 : Nat) = 4) by omega, show ¬ ((10 : Nat) = 5) by omega,
                show ¬ ((10 : Nat) = 6) by omega, show ¬ ((10 : Nat) = 7) by omega,
                show ¬ ((10 : Nat) = 8) by omega, show ¬ ((10 : Nat) = 9) by omega,
                ↓reduceIte]
            simp only [readsOthers, hinstr1]
          have hlab : l = some FamB.f1JumpLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel,
              visibleTo, Instr.readsArrival]
            rw [hro]
          exact Or.inl ⟨hlab, Or.inr (Or.inl ⟨hpc, hvpc⟩)⟩
        · -- stop at context 0: impossible
          exfalso
          rcases hpcDisj with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega
        · -- send at 9
          cases hexec
          have hvpc : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc =
              13 := by
            rw [updAtSelf]
            show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 13
            rw [haj0.1, hpc]
          have hregA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1 := by
            rw [hregA0]; simp only [hpc, show ¬ ((12 : Nat) = 4) by omega, ↓reduceIte]
          have hlab : l = some sjSendLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
              sjSendLabel, readsOthers]
            simp only [hregA, hlabA0, hrelA0, hctlLabA0]
            simp only [authMsg, visibleTo, Instr.readsArrival, Bool.false_and, ↓reduceIte,
              joinLabel_zero_zero, Bool.false_eq_true, ite_false]
          apply Or.inr; apply Or.inl
          exact ⟨hlab, Or.inr (Or.inr (Or.inr ⟨hpc, hvpc⟩))⟩
        · -- jump at 10
          cases hexec
          have hvpc : ((upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
              with pc := 12 }) 0).pc = 12) := by
            rw [updAtSelf]
          have hro : ∀ d cell wt, readsOthers (M.code p_spawnjoin) u
              (.act 0 none false d cell wt false) = false := by
            intro d cell wt
            have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc = some (.jump 12) := by
              rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
              simp only [hpc, show ¬ ((13 : Nat) = 4) by omega, show ¬ ((13 : Nat) = 5) by omega,
                show ¬ ((13 : Nat) = 6) by omega, show ¬ ((13 : Nat) = 7) by omega,
                show ¬ ((13 : Nat) = 8) by omega, show ¬ ((13 : Nat) = 9) by omega,
                show ¬ ((13 : Nat) = 10) by omega, show ¬ ((13 : Nat) = 11) by omega,
                show ¬ ((13 : Nat) = 12) by omega, ↓reduceIte]
            simp only [readsOthers, hinstr1]
          have hlab : l = some FamB.f1JumpLabel := by
            rw [hl]
            simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel,
              visibleTo, Instr.readsArrival]
            rw [hro]
          exact Or.inl ⟨hlab, Or.inr (Or.inr ⟨hpc, hvpc⟩)⟩
      · -- context 1: stop at 8
        have haj1 := ctl_atJoin_fields (hctlInv 1 0).2.2.2.2.2.2.2.2
          (elaborateText p_spawnjoin)
        have hinstr8 : (elaborateText p_spawnjoin).instr (u.ctl 1).pc = some .stop := by
          rw [hpc1, pSpawnJoin_instr]
          simp only [show ¬ ((11 : Nat) = 4) by omega, show ¬ ((11 : Nat) = 5) by omega,
            show ¬ ((11 : Nat) = 6) by omega, show ¬ ((11 : Nat) = 7) by omega,
            show ¬ ((11 : Nat) = 8) by omega, show ¬ ((11 : Nat) = 9) by omega,
            show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte]
        rw [hinstr8] at hinstr
        simp only [Option.some.injEq] at hinstr
        subst hinstr
        cases hexec
        have hvpc1 : ((upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin))) 1).pc =
            11 := by
          simp only [upd, ↓reduceIte]
          exact haj1.1.trans hpc1
        have hvpc0 : ((upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin))) 0).pc =
            (u.ctl 0).pc := by
          simp only [upd, show ¬ ((0 : Ctx) = 1) from Nat.zero_ne_one, ↓reduceIte]
        have hbook1 : Gabbro.Core.Goal.M1.Ac.CtlBook (u.ctl 1) := by
          refine ⟨fun r => (hctlInv 1 r).2.1, fun r => (hctlInv 1 r).2.2.2.2.2.1,
            fun r => (hctlInv 1 r).2.2.2.2.2.2.1, fun r => (hctlInv 1 r).2.2.1, ?_,
            fun r _ => (hctlInv 1 r).2.2.2.2.1, ?_⟩
          · intro e he
            rw [(hctlInv 1 0).2.2.2.2.2.2.2.2] at he
            cases he
          · intro m hm
            rw [(hctlInv 1 1).2.2.2.2.1] at hm
            cases hm
        have hlab : l = some sjEndLabel := by
          rw [hl]
          simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed,
            sjEndLabel, readsOthers, Gabbro.Core.Goal.M1.Ac.ctlLab_atJoin_zero hbook1]
          simp only [visibleTo, Instr.readsArrival]
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        exact ⟨hlab, hstarted, hended, hvpc0, hvpc1⟩
    | env houtStep =>
      rcases sj_outside_class hf' hu' houtStep with (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨x, rfl⟩)
      · have hlab : l = some (.env (.recv c m), false) := by
          rw [hl]
          exact rfl
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        refine ⟨c, m, hlab, ?_⟩
        intro c'
        show ((afterOutside (elaborateText p_spawnjoin) (.recv c m) u.ctl) c').pc =
          (u.ctl c').pc
        simp only [afterOutside]
      · have hlab : l = some (.env .crash, false) := by
          rw [hl]
          exact rfl
        have hpc0 : ((Ctl.init (elaborateText p_spawnjoin)) 0).pc = 4 := by
          simp only [Ctl.init, pSpawnJoin_entry_all,
            show ¬ ((0 : Ctx) = 1) from Nat.zero_ne_one, ↓reduceIte]
        have hpc1' : ((Ctl.init (elaborateText p_spawnjoin)) 1).pc = 11 := by
          simp only [Ctl.init, pSpawnJoin_entry_all, ↓reduceIte]
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
        apply Or.inl
        exact ⟨hlab, hpc0, hpc1'⟩
      · have hlab : l = some (.env (.writeBack x), false) := by
          rw [hl]
          exact rfl
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
        apply Or.inr; apply Or.inl
        refine ⟨x, hlab, ?_⟩
        intro c'
        show ((afterOutside (elaborateText p_spawnjoin) (.writeBack x) u.ctl) c').pc =
          (u.ctl c').pc
        simp only [afterOutside]
    | spec hfin hout hstarted hended hpcEq hwin htrans =>
      rename_i cs pcs ns ws dss scs
      have hro : readsOthers (M.code p_spawnjoin) u
          (.spec cs pcs ns (hw'.timingCell (u.ref.dom cs)) ws scs dss) = false := rfl
      have hlab : l = some (.spec cs pcs ns 0 0 scs dss, false) := by
        rw [hl]
        simp only [Option.map_some, CEv.untimed, hro]
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨cs, pcs, ns, scs, dss, hlab, ?_⟩
      intro c'
      rfl
    | noise htouches =>
      rename_i celln wn
      have hlab : l = some (FamB.f1NoiseLabel celln wn) := by
        rw [hl]
        exact rfl
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
      apply Or.inr; apply Or.inr; apply Or.inr
      refine ⟨celln, wn, hlab, ?_⟩
      intro c'
      rfl
    | glitch hfin hcpu hout hstarted hended =>
      rw [hc'] at hcpu
      cases hcpu
  exact ⟨hinv, hlabel, hpcfact⟩

end Gabbro.Core.Goal.M1
