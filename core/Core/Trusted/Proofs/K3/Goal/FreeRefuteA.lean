module

public import Core.Trusted.Proofs.K3.GuaranteesA
public import Core.Trusted.Proofs.K3.HardwareChoice
public import Core.Trusted.Proofs.Platform.Start

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The free-start refuter at `p0` (for the `NonVacuous` conjunct of the free-start A leg):
  `p0` sends register `0` at its entry without writing it. From the model's empty start that
  register is `0` at label `0`, the send is public and every canonical guarantee holds
  (`k3_aGuarantees`). From a catalogue-conformant free start with every register `1` at the
  top label, the same send carries the top label to channel `0`, which no downward flow
  permits, so `AGuaranteesFrom` fails. Replacing the free-start leg by `True` therefore
  falsifies the refuter conjunct.
-/

/-- The free entry controls of `p0` with every register holding `1`. -/
def p0FreeCtl : Ctx → Ctl := fun c => { Ctl.freeInit (M0.code p0) c with reg := fun _ => 1 }

/-- Those controls are admissible: entry addresses, top labels, values below `2 ^ 64`. -/
theorem p0FreeCtl_admissible : AdmissibleCtl (M0.code p0) p0FreeCtl := by
  intro c
  have h12 : (2 : Nat) ≤ 2 ^ 64 := Nat.le_self_pow (by omega) 2
  refine ⟨rfl, fun r => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl⟩
  · show (1 : Nat) < 2 ^ 64
    exact lt_of_lt_of_le (by omega) h12
  · show (0 : Nat) < 2 ^ 64
    exact Nat.two_pow_pos 64

/-- The label of the entry send from the free controls is the top label. -/
theorem p0FreeCtl_sendLabel :
    joinLabel (joinLabel (joinLabel 0 (1 <<< 64)) (1 <<< 64)) 0 = 1 <<< 64 := by
  have h1 : (0 : Nat) ||| (1 <<< 64) = 1 <<< 64 := by
    rw [Nat.or_comm]
    exact Nat.or_zero _
  simp only [joinLabel, h1, Nat.or_self, Nat.or_zero]

/-- The free-start leg at `p0` is not vacuous: the canonical legs hold from the empty start,
    and one step from the free start above breaks `AGuaranteesFrom` at `NoDownFlow`. -/
theorem m0_freeStart_refuter :
    ∃ h s ctl, M0.rowsHold p0 h ∧ h.faults = false ∧ h.cpuFaults = false ∧
      AdmissibleStart s ∧ s.dom = M0.initDom p0 ∧ s.durRegion = durableOfText p0 ∧
      AdmissibleCtl (M0.code p0) ctl ∧
      (∀ {es u}, ReachesBy (M0.step p0 h) (M0.init p0) es u → M0.AGuarantees p0 h es) ∧
      ∃ es u, ReachesBy (M0.step p0 h) ⟨s, ctl, fun _ => 0, []⟩ es u ∧
        ¬ M0.AGuaranteesFrom p0 h s es := by
  obtain ⟨h, hrows⟩ := p0_rowsHold_witness
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  set u0 : CSys := ⟨M0.start p0, p0FreeCtl, fun _ => 0, []⟩ with hu0def
  have hpc : (u0.ctl 0).pc = 3 := by
    show (p0FreeCtl 0).pc = 3
    simp only [p0FreeCtl, Ctl.freeInit, Ctl.init, p0_code_entry]
  have haj := ctl_atJoin_fields (show (p0FreeCtl 0).ctl = [] from rfl) (M0.code p0)
  have hregA : ((u0.ctl 0).atJoin (M0.code p0)).reg 0 = 1 := (haj.2.1 0).trans rfl
  have hlabA : ((u0.ctl 0).atJoin (M0.code p0)).lab 0 = 1 <<< 64 := (haj.2.2.1 0).trans rfl
  have hctlLabA : ((u0.ctl 0).atJoin (M0.code p0)).ctlLab = 0 := by
    show ((p0FreeCtl 0).atJoin (M0.code p0)).ctlLab = 0
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (M0.code p0).instr (u0.ctl 0).pc = some (.send 0 0 0 0 false none) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hexec : Exec h u0.ref 0 ((u0.ctl 0).atJoin (M0.code p0))
      (h.dur (.send 0 0 0 0 false none) (u0.uarch (h.timingCell (u0.ref.dom 0)))
        (ctlView (u0.ctl 0) (.send 0 0 0 0 false none))) u0.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 0 ⟨((u0.ctl 0).atJoin (M0.code p0)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u0.ctl 0).atJoin (M0.code p0)).lab 0))
          (if false && ((u0.ctl 0).atJoin (M0.code p0)).rel 0 then 0
            else ((u0.ctl 0).atJoin (M0.code p0)).lab 0))
          (((u0.ctl 0).atJoin (M0.code p0)).ctlLab),
        ((u0.ctl 0).atJoin (M0.code p0)).reg 0⟩ 0
        (false && ((u0.ctl 0).atJoin (M0.code p0)).rel 0)
        (authMsg u0.ref 0 ((u0.ctl 0).atJoin (M0.code p0)) none)))
      (((u0.ctl 0).atJoin (M0.code p0)).next) :=
    Exec.send 0 0 0 0 false none
  have hstarted : u0.ref.started 0 = true := rfl
  have hended : u0.ref.ended 0 = false := rfl
  have hnotfinal : ¬ CodeFinal (M0.decl p0) u0 :=
    fun hfinal => Bool.false_ne_true (hfinal 0 hstarted (p0_declAt.1 0))
  have hstep0 := CStep.act hnotfinal (p0_declAt.1 0) hstarted hended hinstr hexec
  have hr : (some (.send 0 ⟨((u0.ctl 0).atJoin (M0.code p0)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u0.ctl 0).atJoin (M0.code p0)).lab 0))
          (if false && ((u0.ctl 0).atJoin (M0.code p0)).rel 0 then 0
            else ((u0.ctl 0).atJoin (M0.code p0)).lab 0))
          (((u0.ctl 0).atJoin (M0.code p0)).ctlLab),
        ((u0.ctl 0).atJoin (M0.code p0)).reg 0⟩ 0
        (false && ((u0.ctl 0).atJoin (M0.code p0)).rel 0)
        (authMsg u0.ref 0 ((u0.ctl 0).atJoin (M0.code p0)) none)) : Option Step) =
      some (.send 0 ⟨1, 1 <<< 64, 1⟩ 0 false none) := by
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
      p0FreeCtl_sendLabel, authMsg, Option.some.injEq, reduceCtorEq]
  rw [hr] at hstep0
  refine ⟨h, M0.start p0, p0FreeCtl, hrows, hf, hc, admissibleStart_empty _ _, rfl, rfl,
    p0FreeCtl_admissible,
    fun hr0 => k3_aGuarantees p0 h m0_accepts_p0 hrows hf hc hr0, _, _,
    ReachesBy.cons _ hstep0 (ReachesBy.refl _), ?_⟩
  intro hg
  have hflow := hg.1.noDownFlow 0 (.send 0 ⟨1, 1 <<< 64, 1⟩ 0 false none) (by
    simp only [emitted, CEv.emit, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.getElem?_cons_zero])
  have hpos : 0 < 1 <<< 64 := by
    rw [Nat.one_shiftLeft]
    exact Nat.two_pow_pos 64
  simp only [noDownFlowAt, State.after, List.take_zero, List.foldl_nil] at hflow
  have hzero : (1 <<< 64) &&& (0 : Nat) = 0 := Nat.and_zero _
  omega

end Gabbro.Core.Goal
