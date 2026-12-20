module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286CourseAct
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  NV:286 for the race text `r286race`: the sixteen steps of trace A and the fourteen
  steps of trace B as `CStep` steps, the two `ReachesBy` runs, their readings as
  `execsA` executions, and the refutation of determinism over A: both executions are
  complete and crash-free, their inputs (none) agree, but the courses of context `1`
  have lengths `13` and `9`, which no renaming (preserving lengths) can identify.
-/

theorem r286raceA_step1 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA0 (M := M))
      (some (.act 0 none false 1 0 0 false)) (r286raceA1 (M := M)) :=
  r286race_step_const hdurEq htouchEq htcellEq r286raceA0_started0 r286raceA0_ended0
    (by rw [r286raceA0_pc hE, r286race_code hE]; simp only [↓reduceIte])

theorem r286raceA_step2 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA1 (M := M))
      (some (.act 0 (some (r286raceLoadStep M (r286raceA1 (M := M)) 0)) true 1 0 0 false))
      (r286raceA2 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceA1_started0 r286raceA1_ended0
    (by
      rw [r286raceA1_pc0 hE, r286race_code hE]
      simp only [show ¬ ((2 : Nat) = 1) by omega, ↓reduceIte])

theorem r286raceA_step3 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA2 (M := M))
      (some (.act 0 none false 1 0 0 false)) (r286raceA3 (M := M)) :=
  r286race_step_branchNext hdurEq htouchEq htcellEq r286raceA2_started0 r286raceA2_ended0
    (by
      rw [r286raceA2_pc0 hE, r286race_code hE]
      simp only [show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega,
        ↓reduceIte])
    r286raceA2_reg1

theorem r286raceA_step4 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA3 (M := M))
      (some (.act 0 (some (r286raceSpawnStep M (r286raceA3 (M := M)) 0)) true 1 0 0 false))
      (r286raceA4 (M := M)) :=
  r286race_step_spawn hdurEq htouchEq htcellEq r286raceA3_started0 r286raceA3_ended0
    (by
      rw [r286raceA3_pc0 hE, r286race_code hE]
      simp only [show ¬ ((4 : Nat) = 1) by omega, show ¬ ((4 : Nat) = 2) by omega,
        show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte])

theorem r286raceA_step5 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA4 (M := M))
      (some (.act 1 none false 1 0 0 false)) (r286raceA5 (M := M)) :=
  r286race_step_const hdurEq htouchEq htcellEq r286raceA4_started1 r286raceA4_ended1
    (by rw [r286raceA4_pc1 hE, r286race_code hE]; simp only [↓reduceIte])

theorem r286raceA_step6 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA5 (M := M))
      (some (.act 1 (some (r286raceLoadStep M (r286raceA5 (M := M)) 1)) true 1 0 0 false))
      (r286raceA6 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceA5_started1 r286raceA5_ended1
    (by
      rw [r286raceA5_pc1 hE, r286race_code hE]
      simp only [show ¬ ((2 : Nat) = 1) by omega, ↓reduceIte])

theorem r286raceA_step7 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA6 (M := M))
      (some (.act 1 none false 1 0 0 false)) (r286raceA7 (M := M)) :=
  r286race_step_branchNext hdurEq htouchEq htcellEq r286raceA6_started1 r286raceA6_ended1
    (by
      rw [r286raceA6_pc1 hE, r286race_code hE]
      simp only [show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega,
        ↓reduceIte])
    r286raceA6_reg1

theorem r286raceA_step8 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA7 (M := M))
      (some (.act 1 (some (r286raceSpawnStep M (r286raceA7 (M := M)) 1)) true 1 0 0 false))
      (r286raceA8 (M := M)) :=
  r286race_step_spawn hdurEq htouchEq htcellEq r286raceA7_started1 r286raceA7_ended1
    (by
      rw [r286raceA7_pc1 hE, r286race_code hE]
      simp only [show ¬ ((4 : Nat) = 1) by omega, show ¬ ((4 : Nat) = 2) by omega,
        show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte])

theorem r286raceA_step9 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA8 (M := M))
      (some (.act 1 (some (r286raceStoreStep M (r286raceA8 (M := M)) 1)) true 1 0 0 false))
      (r286raceA9 (M := M)) :=
  r286race_step_store hdurEq htouchEq htcellEq r286raceA8_started1 r286raceA8_ended1
    (by
      rw [r286raceA8_pc1 hE, r286race_code hE]
      simp only [show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
        show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte])

theorem r286raceA_step10 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA9 (M := M))
      (some (.act 1 (some (r286raceLoadStep M (r286raceA9 (M := M)) 1)) true 1 0 0 false))
      (r286raceA10 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceA9_started1 r286raceA9_ended1
    (by
      rw [r286raceA9_pc1 hE, r286race_code hE]
      simp only [show ¬ ((6 : Nat) = 1) by omega, show ¬ ((6 : Nat) = 2) by omega,
        show ¬ ((6 : Nat) = 3) by omega, show ¬ ((6 : Nat) = 4) by omega,
        show ¬ ((6 : Nat) = 5) by omega, ↓reduceIte])

theorem r286raceA_step11 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA10 (M := M))
      (some (.act 1 (some (r286raceSendStep M (r286raceA10 (M := M)) 1)) true 1 0 0 false))
      (r286raceA11 (M := M)) :=
  r286race_step_send hdurEq htouchEq htcellEq r286raceA10_started1 r286raceA10_ended1
    (by
      rw [r286raceA10_pc1 hE, r286race_code hE]
      simp only [show ¬ ((7 : Nat) = 1) by omega, show ¬ ((7 : Nat) = 2) by omega,
        show ¬ ((7 : Nat) = 3) by omega, show ¬ ((7 : Nat) = 4) by omega,
        show ¬ ((7 : Nat) = 5) by omega, show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte])

theorem r286raceA_step12 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA11 (M := M))
      (some (.act 1 (some (.endCtx 1 (((r286raceA11 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false)) (r286raceA12 (M := M)) :=
  r286race_step_stop hdurEq htouchEq htcellEq r286raceA11_started1 r286raceA11_ended1
    (by
      rw [r286raceA11_pc1 hE, r286race_code hE]
      simp only [show ¬ ((8 : Nat) = 1) by omega, show ¬ ((8 : Nat) = 2) by omega,
        show ¬ ((8 : Nat) = 3) by omega, show ¬ ((8 : Nat) = 4) by omega,
        show ¬ ((8 : Nat) = 5) by omega, show ¬ ((8 : Nat) = 6) by omega,
        show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte])

theorem r286raceA_step13 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA12 (M := M))
      (some (.act 0 (some (r286raceStoreStep M (r286raceA12 (M := M)) 0)) true 1 0 0 false))
      (r286raceA13 (M := M)) :=
  r286race_step_store hdurEq htouchEq htcellEq r286raceA12_started0 r286raceA12_ended0
    (by
      rw [r286raceA12_pc0 hE, r286race_code hE]
      simp only [show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
        show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte])

theorem r286raceA_step14 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA13 (M := M))
      (some (.act 0 (some (r286raceLoadStep M (r286raceA13 (M := M)) 0)) true 1 0 0 false))
      (r286raceA14 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceA13_started0 r286raceA13_ended0
    (by
      rw [r286raceA13_pc0 hE, r286race_code hE]
      simp only [show ¬ ((6 : Nat) = 1) by omega, show ¬ ((6 : Nat) = 2) by omega,
        show ¬ ((6 : Nat) = 3) by omega, show ¬ ((6 : Nat) = 4) by omega,
        show ¬ ((6 : Nat) = 5) by omega, ↓reduceIte])

theorem r286raceA_step15 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA14 (M := M))
      (some (.act 0 (some (r286raceSendStep M (r286raceA14 (M := M)) 0)) true 1 0 0 false))
      (r286raceA15 (M := M)) :=
  r286race_step_send hdurEq htouchEq htcellEq r286raceA14_started0 r286raceA14_ended0
    (by
      rw [r286raceA14_pc0 hE, r286race_code hE]
      simp only [show ¬ ((7 : Nat) = 1) by omega, show ¬ ((7 : Nat) = 2) by omega,
        show ¬ ((7 : Nat) = 3) by omega, show ¬ ((7 : Nat) = 4) by omega,
        show ¬ ((7 : Nat) = 5) by omega, show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte])

theorem r286raceA_step16 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceA15 (M := M))
      (some (.act 0 (some (.endCtx 0 (((r286raceA15 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false)) (r286raceA16 (M := M)) :=
  r286race_step_stop hdurEq htouchEq htcellEq r286raceA15_started0 r286raceA15_ended0
    (by
      rw [r286raceA15_pc0 hE, r286race_code hE]
      simp only [show ¬ ((8 : Nat) = 1) by omega, show ¬ ((8 : Nat) = 2) by omega,
        show ¬ ((8 : Nat) = 3) by omega, show ¬ ((8 : Nat) = 4) by omega,
        show ¬ ((8 : Nat) = 5) by omega, show ¬ ((8 : Nat) = 6) by omega,
        show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte])

theorem r286raceB_step1 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB0 (M := M))
      (some (.act 0 none false 1 0 0 false)) (r286raceB1 (M := M)) :=
  r286race_step_const hdurEq htouchEq htcellEq r286raceB0_started0 r286raceB0_ended0
    (by rw [r286raceB0_pc hE, r286race_code hE]; simp only [↓reduceIte])

theorem r286raceB_step2 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB1 (M := M))
      (some (.act 0 (some (r286raceLoadStep M (r286raceB1 (M := M)) 0)) true 1 0 0 false))
      (r286raceB2 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceB1_started0 r286raceB1_ended0
    (by
      rw [r286raceB1_pc0 hE, r286race_code hE]
      simp only [show ¬ ((2 : Nat) = 1) by omega, ↓reduceIte])

theorem r286raceB_step3 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB2 (M := M))
      (some (.act 0 none false 1 0 0 false)) (r286raceB3 (M := M)) :=
  r286race_step_branchNext hdurEq htouchEq htcellEq r286raceB2_started0 r286raceB2_ended0
    (by
      rw [r286raceB2_pc0 hE, r286race_code hE]
      simp only [show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega,
        ↓reduceIte])
    r286raceB2_reg1

theorem r286raceB_step4 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB3 (M := M))
      (some (.act 0 (some (r286raceSpawnStep M (r286raceB3 (M := M)) 0)) true 1 0 0 false))
      (r286raceB4 (M := M)) :=
  r286race_step_spawn hdurEq htouchEq htcellEq r286raceB3_started0 r286raceB3_ended0
    (by
      rw [r286raceB3_pc0 hE, r286race_code hE]
      simp only [show ¬ ((4 : Nat) = 1) by omega, show ¬ ((4 : Nat) = 2) by omega,
        show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte])

theorem r286raceB_step5 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB4 (M := M))
      (some (.act 0 (some (r286raceStoreStep M (r286raceB4 (M := M)) 0)) true 1 0 0 false))
      (r286raceB5 (M := M)) :=
  r286race_step_store hdurEq htouchEq htcellEq r286raceB4_started0 r286raceB4_ended0
    (by
      rw [r286raceB4_pc0 hE, r286race_code hE]
      simp only [show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
        show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte])

theorem r286raceB_step6 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB5 (M := M))
      (some (.act 0 (some (r286raceLoadStep M (r286raceB5 (M := M)) 0)) true 1 0 0 false))
      (r286raceB6 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceB5_started0 r286raceB5_ended0
    (by
      rw [r286raceB5_pc0 hE, r286race_code hE]
      simp only [show ¬ ((6 : Nat) = 1) by omega, show ¬ ((6 : Nat) = 2) by omega,
        show ¬ ((6 : Nat) = 3) by omega, show ¬ ((6 : Nat) = 4) by omega,
        show ¬ ((6 : Nat) = 5) by omega, ↓reduceIte])

theorem r286raceB_step7 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB6 (M := M))
      (some (.act 0 (some (r286raceSendStep M (r286raceB6 (M := M)) 0)) true 1 0 0 false))
      (r286raceB7 (M := M)) :=
  r286race_step_send hdurEq htouchEq htcellEq r286raceB6_started0 r286raceB6_ended0
    (by
      rw [r286raceB6_pc0 hE, r286race_code hE]
      simp only [show ¬ ((7 : Nat) = 1) by omega, show ¬ ((7 : Nat) = 2) by omega,
        show ¬ ((7 : Nat) = 3) by omega, show ¬ ((7 : Nat) = 4) by omega,
        show ¬ ((7 : Nat) = 5) by omega, show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte])

theorem r286raceB_step8 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB7 (M := M))
      (some (.act 0 (some (.endCtx 0 (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false)) (r286raceB8 (M := M)) :=
  r286race_step_stop hdurEq htouchEq htcellEq r286raceB7_started0 r286raceB7_ended0
    (by
      rw [r286raceB7_pc0 hE, r286race_code hE]
      simp only [show ¬ ((8 : Nat) = 1) by omega, show ¬ ((8 : Nat) = 2) by omega,
        show ¬ ((8 : Nat) = 3) by omega, show ¬ ((8 : Nat) = 4) by omega,
        show ¬ ((8 : Nat) = 5) by omega, show ¬ ((8 : Nat) = 6) by omega,
        show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte])

theorem r286raceB_step9 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB8 (M := M))
      (some (.act 1 none false 1 0 0 false)) (r286raceB9 (M := M)) :=
  r286race_step_const hdurEq htouchEq htcellEq r286raceB8_started1 r286raceB8_ended1
    (by rw [r286raceB8_pc1 hE, r286race_code hE]; simp only [↓reduceIte])

theorem r286raceB_step10 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB9 (M := M))
      (some (.act 1 (some (r286raceLoadStep M (r286raceB9 (M := M)) 1)) true 1 0 0 false))
      (r286raceB10 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceB9_started1 r286raceB9_ended1
    (by
      rw [r286raceB9_pc1 hE, r286race_code hE]
      simp only [show ¬ ((2 : Nat) = 1) by omega, ↓reduceIte])

theorem r286raceB_step11 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB10 (M := M))
      (some (.act 1 none false 1 0 0 false)) (r286raceB11 (M := M)) :=
  r286race_step_branchTaken hdurEq htouchEq htcellEq r286raceB10_started1
    r286raceB10_ended1
    (by
      rw [r286raceB10_pc1 hE, r286race_code hE]
      simp only [show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega,
        ↓reduceIte])
    (by rw [r286raceB10_reg1]; omega)

theorem r286raceB_step12 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB11 (M := M))
      (some (.act 1 (some (r286raceLoadStep M (r286raceB11 (M := M)) 1)) true 1 0 0 false))
      (r286raceB12 (M := M)) :=
  r286race_step_load hdurEq htouchEq htcellEq r286raceB11_started1 r286raceB11_ended1
    (by
      rw [r286raceB11_pc1 hE, r286race_code hE]
      simp only [show ¬ ((9 : Nat) = 1) by omega, show ¬ ((9 : Nat) = 2) by omega,
        show ¬ ((9 : Nat) = 3) by omega, show ¬ ((9 : Nat) = 4) by omega,
        show ¬ ((9 : Nat) = 5) by omega, show ¬ ((9 : Nat) = 6) by omega,
        show ¬ ((9 : Nat) = 7) by omega, show ¬ ((9 : Nat) = 8) by omega, ↓reduceIte])

theorem r286raceB_step13 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB12 (M := M))
      (some (.act 1 (some (r286raceSendStep M (r286raceB12 (M := M)) 1)) true 1 0 0 false))
      (r286raceB13 (M := M)) :=
  r286race_step_send hdurEq htouchEq htcellEq r286raceB12_started1 r286raceB12_ended1
    (by
      rw [r286raceB12_pc1 hE, r286race_code hE]
      simp only [show ¬ ((10 : Nat) = 1) by omega, show ¬ ((10 : Nat) = 2) by omega,
        show ¬ ((10 : Nat) = 3) by omega, show ¬ ((10 : Nat) = 4) by omega,
        show ¬ ((10 : Nat) = 5) by omega, show ¬ ((10 : Nat) = 6) by omega,
        show ¬ ((10 : Nat) = 7) by omega, show ¬ ((10 : Nat) = 8) by omega,
        show ¬ ((10 : Nat) = 9) by omega, ↓reduceIte])

theorem r286raceB_step14 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    CStep (M.code r286race) (M.decl r286race) h (r286raceB13 (M := M))
      (some (.act 1 (some (.endCtx 1 (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab)) true 1 0 0 false)) (r286raceB14 (M := M)) :=
  r286race_step_stop hdurEq htouchEq htcellEq r286raceB13_started1 r286raceB13_ended1
    (by
      rw [r286raceB13_pc1 hE, r286race_code hE]
      simp only [show ¬ ((11 : Nat) = 1) by omega, show ¬ ((11 : Nat) = 2) by omega,
        show ¬ ((11 : Nat) = 3) by omega, show ¬ ((11 : Nat) = 4) by omega,
        show ¬ ((11 : Nat) = 5) by omega, show ¬ ((11 : Nat) = 6) by omega,
        show ¬ ((11 : Nat) = 7) by omega, show ¬ ((11 : Nat) = 8) by omega,
        show ¬ ((11 : Nat) = 9) by omega, show ¬ ((11 : Nat) = 10) by omega,
        ↓reduceIte])

/-- Trace A reaches its final state along its sixteen labels. -/
theorem r286raceA_reaches {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    ReachesBy (M.step r286race h) (M.init r286race) (r286raceLabelsA (M := M))
      (r286raceA16 (M := M)) :=
  ReachesBy.cons _ (r286raceA_step1 hE hdurEq htouchEq htcellEq)
    (ReachesBy.cons _ (r286raceA_step2 hE hdurEq htouchEq htcellEq)
      (ReachesBy.cons _ (r286raceA_step3 hE hdurEq htouchEq htcellEq)
        (ReachesBy.cons _ (r286raceA_step4 hE hdurEq htouchEq htcellEq)
          (ReachesBy.cons _ (r286raceA_step5 hE hdurEq htouchEq htcellEq)
            (ReachesBy.cons _ (r286raceA_step6 hE hdurEq htouchEq htcellEq)
              (ReachesBy.cons _ (r286raceA_step7 hE hdurEq htouchEq htcellEq)
                (ReachesBy.cons _ (r286raceA_step8 hE hdurEq htouchEq htcellEq)
                  (ReachesBy.cons _ (r286raceA_step9 hE hdurEq htouchEq htcellEq)
                    (ReachesBy.cons _ (r286raceA_step10 hE hdurEq htouchEq htcellEq)
                      (ReachesBy.cons _ (r286raceA_step11 hE hdurEq htouchEq htcellEq)
                        (ReachesBy.cons _ (r286raceA_step12 hE hdurEq htouchEq htcellEq)
                          (ReachesBy.cons _ (r286raceA_step13 hE hdurEq htouchEq htcellEq)
                            (ReachesBy.cons _ (r286raceA_step14 hE hdurEq htouchEq htcellEq)
                              (ReachesBy.cons _ (r286raceA_step15 hE hdurEq htouchEq htcellEq)
                                (ReachesBy.cons _
                                  (r286raceA_step16 hE hdurEq htouchEq htcellEq)
                                  (ReachesBy.refl _))))))))))))))))

/-- Trace B reaches its final state along its fourteen labels. -/
theorem r286raceB_reaches {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    ReachesBy (M.step r286race h) (M.init r286race) (r286raceLabelsB (M := M))
      (r286raceB14 (M := M)) :=
  ReachesBy.cons _ (r286raceB_step1 hE hdurEq htouchEq htcellEq)
    (ReachesBy.cons _ (r286raceB_step2 hE hdurEq htouchEq htcellEq)
      (ReachesBy.cons _ (r286raceB_step3 hE hdurEq htouchEq htcellEq)
        (ReachesBy.cons _ (r286raceB_step4 hE hdurEq htouchEq htcellEq)
          (ReachesBy.cons _ (r286raceB_step5 hE hdurEq htouchEq htcellEq)
            (ReachesBy.cons _ (r286raceB_step6 hE hdurEq htouchEq htcellEq)
              (ReachesBy.cons _ (r286raceB_step7 hE hdurEq htouchEq htcellEq)
                (ReachesBy.cons _ (r286raceB_step8 hE hdurEq htouchEq htcellEq)
                  (ReachesBy.cons _ (r286raceB_step9 hE hdurEq htouchEq htcellEq)
                    (ReachesBy.cons _ (r286raceB_step10 hE hdurEq htouchEq htcellEq)
                      (ReachesBy.cons _ (r286raceB_step11 hE hdurEq htouchEq htcellEq)
                        (ReachesBy.cons _ (r286raceB_step12 hE hdurEq htouchEq htcellEq)
                          (ReachesBy.cons _ (r286raceB_step13 hE hdurEq htouchEq htcellEq)
                            (ReachesBy.cons _ (r286raceB_step14 hE hdurEq htouchEq htcellEq)
                              (ReachesBy.refl _))))))))))))))

/-- Trace A is an `execsA` execution of `r286race`. -/
theorem r286raceA_execsA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    M.execsA r286race h (r286raceRunXA (M := M)) := by
  refine ⟨r286raceLabelsA (M := M), r286raceA16 (M := M),
    r286raceA_reaches hE hdurEq htouchEq htcellEq, ?_⟩
  simp only [r286raceRunXA, r286race_evsA hE]

/-- Trace B is an `execsA` execution of `r286race`. -/
theorem r286raceB_execsA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    M.execsA r286race h (r286raceRunXB (M := M)) := by
  refine ⟨r286raceLabelsB (M := M), r286raceB14 (M := M),
    r286raceB_reaches hE hdurEq htouchEq htcellEq, ?_⟩
  simp only [r286raceRunXB, r286race_evsB hE]

/-- NV:286: a refused well-formed deterministic text breaking determinism over A. -/
theorem k3m1_nv286 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r286race = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
      ¬ DeterministicRuns (M.execsA p h) (M.decl p).outside := by
  obtain ⟨h0, hplat, -, hcpu, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hrows : M.rowsHold r286race h0 := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r286race_rowsOf hE] at hi
      cases hi
    · rw [r286race_os (M := M)]
      exact hblindH
  refine ⟨r286race, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r286race_wellFormed, hrows, r286race_deterministic (M := M), hcpu, ?_⟩
  intro hdet
  obtain ⟨_θ, _hagree, hcourse⟩ := hdet (r286raceRunXA (M := M)) (r286raceRunXB (M := M))
    (r286raceA_execsA hE hdurEq htouchEq htcellEq)
    (r286raceB_execsA hE hdurEq htouchEq htcellEq) 0 ⟨id, r286raceAct_inputsAgree⟩
  have heq := (hcourse 1 r286raceActEsA r286raceActEsB r286raceActA_course
    r286raceActB_course).2 r286raceActA_complete r286raceActB_complete
    r286raceActA_noCrash r286raceActB_noCrash
  have hlen := congrArg List.length heq
  simp only [List.length_map, r286raceActEsA, r286raceActEsB, List.length_cons,
    List.length_nil] at hlen
  omega

end Gabbro.Core.Goal.M1.RefNamed
