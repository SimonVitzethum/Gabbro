module

public import Core.Trusted.Proofs.K3.GuaranteesA
public import Core.Trusted.Proofs.K3.HardwareChoice
public import Core.Trusted.Proofs.Ideal.Lawful
public import Core.Trusted.Proofs.Ideal.IdealSound

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Machine A read through the ideal construction (`implOf`) at `p0`: the classification of the
  implementation steps (labels, program counters, timing-cell updates), the steps that exist at
  the two program counters, being at the end of a unit, and the hoist/permutation facts; the
  A leg of `RefinesIdeal` for `M0` at `p0` is proved in `RefinesAPos`.
-/

/-- A hardware choice satisfying the rows of `p0` whose timing cell is constantly `0`, whose
    outside touches every cell, whose touch is constantly `0`, and which never crashes. -/
theorem p0_counter_hw : ∃ h, M0.rowsHold p0 h ∧ h.crashes = false ∧
    h.timingCell = (fun _ => 0) ∧ (∀ a, h.outsideTouches a = true) ∧
    h.touch = (fun _ _ _ => 0) := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := false, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, specWindow := 0,
    timingCell := fun _ => 0, outsideTouches := fun _ => true, imageIntact := true } with hhdef
  have hplat : h.PlatformOk := by
    refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  have hblindEq : h.blindHost =
      ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false := by
    rw [p0_blind_false]
  refine ⟨h, ⟨?_, hplat, hblindEq⟩, rfl, rfl, fun _ => rfl, rfl⟩
  intro i hi
  rw [p0_rowsOf] at hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · show h.cpuFaults = false
    rfl
  · show h.faults = false
    rfl
  · show h.imageIntact = true
    rfl

/-- The label of the sending step of context `0` at `p0` in the ideal construction. -/
def sendLabel : CEv × Bool := (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true 0 0 0 false, false)

/-- The label of the jumping step of context `0` at `p0` in the ideal construction. -/
def jumpLabel : CEv × Bool := (.act 0 none false 0 0 0 false, false)

/-- The label of a receive of context `0` in the ideal construction. -/
def recvLabel (m : Msg) : CEv × Bool := (.env (.recv 0 m), false)
/-- The label of a noise step in the ideal construction. -/
def noiseLabel (cell w : Nat) : CEv × Bool := (.noise cell w, false)

/-- The labels a step of machine A at `p0` can carry in the ideal construction. -/
def P0LabelForm (l : Option (CEv × Bool)) : Prop :=
  l = some sendLabel ∨ l = some jumpLabel ∨ (∃ m, l = some (.env (.recv 0 m), false)) ∨
  l = some (.env .crash, false) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
  (∃ pc n sc ds, l = some (.spec 0 pc n 0 0 sc ds, false)) ∨
  ∃ cell w, l = some (noiseLabel cell w)

theorem impl_actor_send {h : Hw} {u : CSys} :
    (impl M0 p0 h).actor u (some sendLabel) = some 0 := rfl

theorem impl_actor_jump {h : Hw} {u : CSys} :
    (impl M0 p0 h).actor u (some jumpLabel) = some 0 := rfl

theorem impl_actor_noise {h : Hw} {u : CSys} {cell w : Nat} :
    (impl M0 p0 h).actor u (some (noiseLabel cell w)) = none := rfl

theorem impl_actor_recv {h : Hw} {u : CSys} {m : Msg} :
    (impl M0 p0 h).actor u (some (.env (.recv 0 m), false)) = none := rfl

theorem impl_actor_crash {h : Hw} {u : CSys} :
    (impl M0 p0 h).actor u (some (.env .crash, false)) = none := rfl

theorem impl_actor_writeBack {h : Hw} {u : CSys} {x : Nat} :
    (impl M0 p0 h).actor u (some (.env (.writeBack x), false)) = none := rfl

theorem impl_actor_spec {h : Hw} {u : CSys} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M0 p0 h).actor u (some (.spec 0 pc n 0 0 sc ds, false)) = none := rfl

theorem impl_visible_send {h : Hw} : (impl M0 p0 h).visible (some sendLabel) = true := rfl

theorem impl_visible_jump {h : Hw} : (impl M0 p0 h).visible (some jumpLabel) = false := rfl

theorem impl_visible_noise {h : Hw} {cell w : Nat} :
    (impl M0 p0 h).visible (some (noiseLabel cell w)) = true := rfl

theorem impl_visible_recv {h : Hw} {m : Msg} :
    (impl M0 p0 h).visible (some (.env (.recv 0 m), false)) = true := rfl

theorem impl_visible_crash {h : Hw} :
    (impl M0 p0 h).visible (some (.env .crash, false)) = true := rfl

theorem impl_visible_writeBack {h : Hw} {x : Nat} :
    (impl M0 p0 h).visible (some (.env (.writeBack x), false)) = true := rfl

theorem impl_visible_spec {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M0 p0 h).visible (some (.spec 0 pc n 0 0 sc ds, false)) = false := rfl

theorem impl_error_send {h : Hw} : (impl M0 p0 h).error (some sendLabel) = false := rfl

theorem impl_error_jump {h : Hw} : (impl M0 p0 h).error (some jumpLabel) = false := rfl

theorem impl_error_noise {h : Hw} {cell w : Nat} :
    (impl M0 p0 h).error (some (noiseLabel cell w)) = false := rfl

theorem impl_error_recv {h : Hw} {m : Msg} :
    (impl M0 p0 h).error (some (.env (.recv 0 m), false)) = false := rfl

theorem impl_error_crash {h : Hw} :
    (impl M0 p0 h).error (some (.env .crash, false)) = false := rfl

theorem impl_error_writeBack {h : Hw} {x : Nat} :
    (impl M0 p0 h).error (some (.env (.writeBack x), false)) = false := rfl

theorem impl_error_spec {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M0 p0 h).error (some (.spec 0 pc n 0 0 sc ds, false)) = false := rfl

theorem impl_probe_send {h : Hw} : (impl M0 p0 h).probe (some sendLabel) = none := rfl

theorem impl_probe_jump {h : Hw} : (impl M0 p0 h).probe (some jumpLabel) = none := rfl

theorem impl_probe_noise {h : Hw} {cell w : Nat} :
    (impl M0 p0 h).probe (some (noiseLabel cell w)) = none := rfl

theorem impl_probe_recv {h : Hw} {m : Msg} :
    (impl M0 p0 h).probe (some (.env (.recv 0 m), false)) = none := rfl

theorem impl_probe_spec {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M0 p0 h).probe (some (.spec 0 pc n 0 0 sc ds, false)) = some 0 := rfl

theorem impl_probe_crash {h : Hw} :
    (impl M0 p0 h).probe (some (.env .crash, false)) = none := rfl

theorem impl_probe_writeBack {h : Hw} {x : Nat} :
    (impl M0 p0 h).probe (some (.env (.writeBack x), false)) = none := rfl

theorem impl_shown_send {h : Hw} : (impl M0 p0 h).shown (some sendLabel) = true := rfl

theorem impl_shown_jump {h : Hw} : (impl M0 p0 h).shown (some jumpLabel) = false := rfl

theorem impl_shown_noise {h : Hw} {cell w : Nat} :
    (impl M0 p0 h).shown (some (noiseLabel cell w)) = true := rfl

theorem impl_shown_recv {h : Hw} {m : Msg} :
    (impl M0 p0 h).shown (some (.env (.recv 0 m), false)) = true := rfl

theorem impl_shown_crash {h : Hw} :
    (impl M0 p0 h).shown (some (.env .crash, false)) = true := rfl

theorem impl_shown_writeBack {h : Hw} {x : Nat} :
    (impl M0 p0 h).shown (some (.env (.writeBack x), false)) = true := rfl

theorem impl_shown_spec {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M0 p0 h).shown (some (.spec 0 pc n 0 0 sc ds, false)) = true := rfl

theorem impl_peek_form {h : Hw} {l : Option (CEv × Bool)} :
    (impl M0 p0 h).peek l = false := rfl

theorem impl_mid_send {h : Hw} {u : CSys} {c : Nat} :
    (impl M0 p0 h).midCan u (some sendLabel) c = false := rfl

theorem impl_mid_jump {h : Hw} {u : CSys} {c : Nat} :
    (impl M0 p0 h).midCan u (some jumpLabel) c = false := rfl

theorem impl_mid_crash {h : Hw} {u : CSys} {c : Nat} :
    (impl M0 p0 h).midCan u (some (.env .crash, false)) c = false := rfl

theorem impl_mid_spec {h : Hw} {u : CSys} {pc n : Nat} {sc : List TChoice} {ds : Nat} {c : Nat} :
    (impl M0 p0 h).midCan u (some (.spec 0 pc n 0 0 sc ds, false)) c = false := rfl

theorem impl_forces_recv {h : Hw} {m : Msg} :
    (impl M0 p0 h).forces (some (recvLabel m)) = none := rfl

theorem impl_endsAll_recv {h : Hw} {m : Msg} :
    (impl M0 p0 h).endsAll (some (recvLabel m)) = false := rfl

/-- A context with an open unit is started. -/
theorem openUnitA_started {code : Code} {decl : Decl} {hw : Hw} {s : CSys} {c : Nat}
    (hopen : openUnitA code decl hw s c) : s.ref.started c = true := by
  obtain ⟨e', w, v, hstep, r, vis, d, cell, wt, _rd, rfl, -⟩ := hopen
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec => exact hstarted

theorem impl_forces_send {h : Hw} : (impl M0 p0 h).forces (some sendLabel) = none := rfl

theorem impl_forces_jump {h : Hw} : (impl M0 p0 h).forces (some jumpLabel) = none := rfl

theorem impl_forces_noise {h : Hw} {cell w : Nat} :
    (impl M0 p0 h).forces (some (noiseLabel cell w)) = none := rfl

theorem impl_endsAll_send {h : Hw} : (impl M0 p0 h).endsAll (some sendLabel) = false := rfl

theorem impl_endsAll_jump {h : Hw} : (impl M0 p0 h).endsAll (some jumpLabel) = false := rfl

theorem impl_endsAll_noise {h : Hw} {cell w : Nat} :
    (impl M0 p0 h).endsAll (some (noiseLabel cell w)) = false := rfl

/-- The program counter of context `0` is not final at an invariant state: context `0` is
    started and has not ended. -/
theorem not_codeFinal_p0 {u : CSys} (hu : P0Inv u) : ¬ CodeFinal (M0.decl p0) u := by
  intro hfin
  have hst : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hend := hfin 0 hst (p0_declAt.1 0)
  rw [hu.1.2.1 0] at hend
  cases hend

/-- The control of context `0` at an invariant state has every register empty and zero (the
    `atJoin` facts at register `0`). -/
theorem atJoin_reg0 {u : CSys} (hu : P0Inv u) :
    ((u.ctl 0).atJoin (M0.code p0)).reg 0 = 0 ∧
    ((u.ctl 0).atJoin (M0.code p0)).lab 0 = 0 ∧
    ((u.ctl 0).atJoin (M0.code p0)).ctlLab = 0 := by
  have hctl0 : (u.ctl 0).ctl = [] := (hu.2.2.2 0 0).2.2.2.2.2.2.2.2
  have haj := ctl_atJoin_fields hctl0 (M0.code p0)
  refine ⟨(haj.2.1 0).trans (hu.2.2.2 0 0).1, (haj.2.2.1 0).trans (hu.2.2.2 0 0).2.1, ?_⟩
  simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]

/-- The sending step of context `0` exists at program counter `0` in the ideal construction. -/
theorem send_step_exists {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 4) :
    ∃ v, (impl M0 p0 h).step u (some sendLabel) v ∧ (v.ctl 0).pc = 5 ∧ P0Inv v ∧
      v.uarch = upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M0.code p0)).next)
            (.send 0 0 0 0 false none))) := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.send 0 0 0 0 false none) := by
    rw [hpc]
    simp only [p0_code_instr, show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
  have hexec := Exec.send (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M0.code p0))
    (d := hw'.dur (.send 0 0 0 0 false none) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 0 0 0 false none)))
    (tl := u.wallTimeline) 0 0 0 0 false none
  have hstepC := CStep.act (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (not_codeFinal_p0 hu) (p0_declAt.1 0) hstarted (hu.1.2.1 0) hinstr hexec
  obtain ⟨hregA, hlabA, hctlLabA⟩ := atJoin_reg0 hu
  have haj := ctl_atJoin_fields (hu.2.2.2 0 0).2.2.2.2.2.2.2.2 (M0.code p0)
  have hro : ∀ (m : Msg) (au : Option Msg) (rel vv : Bool) (d cell w : Nat) (rd : Bool),
      readsOthers (M0.code p0) u (.act 0 (some (.send 0 m 0 rel au)) vv d cell w rd) = false :=
    fun m au rel vv d cell w rd => rfl
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, sendLabel, hro]
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel_zero_zero,
      authMsg, visibleTo, Bool.false_eq_true, ite_false]
    rfl
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 5
    rw [haj.1, hpc]
  · exact (cstep_p0_class hf' hc' hu hstepC).1
  · rfl

/-- The jumping step of context `0` exists at program counter `1` in the ideal construction. -/
theorem jump_step_exists {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5) :
    ∃ v, (impl M0 p0 h).step u (some jumpLabel) v ∧ (v.ctl 0).pc = 3 ∧ P0Inv v ∧
      v.uarch = upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump 3)
          (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3))) := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.jump 3) := by
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
      ↓reduceIte, ↓reduceIte]
  have hexec := Exec.jump (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M0.code p0))
    (d := hw'.dur (.jump 3) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump 3)))
    (tl := u.wallTimeline) 3
  have hstepC := CStep.act (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (not_codeFinal_p0 hu) (p0_declAt.1 0) hstarted (hu.1.2.1 0) hinstr hexec
  have hinstr1 : (M0.code p0).instr 5 = some (.jump 3) := by
    rw [p0_code_instr]
    simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
      ↓reduceIte, ↓reduceIte]
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Option.map_some, CEv.untimed, Option.map_none, jumpLabel, Instr.readsArrival]
    simp only [visibleTo]
    have hro : readsOthers (M0.code p0) u (.act 0 none false
        (hw'.dur (.jump 3) (u.uarch (hw'.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.jump 3))) (hw'.timingCell (u.ref.dom 0))
        (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump 3)
          (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3))) false) =
        false := by
      simp only [readsOthers, hpc, hinstr1]
    rw [hro]
    rfl
  · show (upd u.ctl 0 ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) 0).pc = 3
    rw [updAtSelf]
  · exact (cstep_p0_class hf' hc' hu hstepC).1
  · rfl

/-- The writing step of context `0` exists at program counter `3` in the ideal construction: it
    stands at the silent jump label and moves to the send at `4`. -/
theorem const_step_exists {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 3) :
    ∃ v, (impl M0 p0 h).step u (some jumpLabel) v ∧ (v.ctl 0).pc = 4 ∧ P0Inv v ∧
      v.uarch = upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
          (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
            (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0))) := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2 0 0
  have haj := ctl_atJoin_fields hctl0 (M0.code p0)
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hexec := Exec.const (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M0.code p0))
    (d := hw'.dur (.const 0 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 0 0)))
    (tl := u.wallTimeline) 0 0
  have hstepC := CStep.act (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (not_codeFinal_p0 hu) (p0_declAt.1 0) hstarted (hu.1.2.1 0) hinstr hexec
  have hinstr1 : (M0.code p0).instr 3 = some (.const 0 0) := by
    rw [p0_code_instr]
    simp only [↓reduceIte]
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Option.map_some, CEv.untimed, Option.map_none, jumpLabel, Instr.readsArrival]
    simp only [visibleTo]
    have hro : readsOthers (M0.code p0) u (.act 0 none false
        (hw'.dur (.const 0 0) (u.uarch (hw'.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.const 0 0))) (hw'.timingCell (u.ref.dom 0))
        (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.const 0 0)
          (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
            (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) (.const 0 0))) false) =
        false := by
      simp only [readsOthers, hpc, hinstr1]
    rw [hro]
    rfl
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 4
    rw [haj.1, hpc]
  · exact (cstep_p0_class hf' hc' hu hstepC).1
  · rfl
/-- The noise step at a touched cell exists in the ideal construction. -/
theorem noise_step_exists {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {cell w : Nat} (ht : h.outsideTouches cell = true) :
    ∃ v, (impl M0 p0 h).step u (some (noiseLabel cell w)) v ∧
      v = ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩ ∧ P0Inv v := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  have ht' : hw'.outsideTouches cell = true := ht
  have hstepC := CStep.noise (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (u := u) (cell := cell) (w := w) ht'
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, rfl, ?_⟩
  · have hun : CEv.untimed (.noise cell w) = .noise cell w := rfl
    have hro : readsOthers (M0.code p0) u (.noise cell w) = false := rfl
    simp only [Option.map_some, hun, hro, noiseLabel]
    rfl
  · exact (cstep_p0_class hf' hc' hu hstepC).1

/-- At program counter `1` of an invariant state, context `0` has an open unit: its jump step there
    is silent. -/
theorem openUnitA_p0_pc1 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5) :
    openUnitA (M0.code p0) (M0.decl p0) h u 0 := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.jump 3) := by
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
      ↓reduceIte, ↓reduceIte]
  have hexec := Exec.jump (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M0.code p0))
    (d := hw'.dur (.jump 3) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump 3)))
    (tl := u.wallTimeline) 3
  have hstepC := CStep.act (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    (not_codeFinal_p0 hu) (p0_declAt.1 0) hstarted (hu.1.2.1 0) hinstr hexec
  have hinstr1 : (M0.code p0).instr 5 = some (.jump 3) := by
    rw [p0_code_instr]
    simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
      ↓reduceIte, ↓reduceIte]
  refine ⟨some _, fun _ => 0, _, hstepC, none, false,
    hw'.dur (.jump 3) (u.uarch (hw'.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.jump 3)),
    hw'.timingCell (u.ref.dom 0),
    hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump 3)
      (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3)), false, rfl, ?_⟩
  have hro : readsOthers (M0.code p0) u (.act 0 none false
      (hw'.dur (.jump 3) (u.uarch (hw'.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump 3))) (hw'.timingCell (u.ref.dom 0))
      (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump 3)
        (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 }) (.jump 3))) false) =
      false := by
    simp only [readsOthers, hpc, hinstr1]
  simp only [hro, Bool.false_or]

/-- The receive step of context `0` exists in the ideal construction, with its constructor successor. -/
theorem recv_step_exists {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {m : Msg} (hl : m.label = 0) (hp : m.payload < 2 ^ 64) :
    ∃ v, (impl M0 p0 h).step u (some (recvLabel m)) v ∧
      v = ⟨Step.apply u.ref (.recv 0 m), u.ctl, u.uarch, u.timeline⟩ ∧ P0Inv v := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hqlab : ∀ q, (M0.decl p0).qlabel q = 0 := p0_declAt.2.1
  have hOutside : OutsideStep (M0.decl p0) hw' hw'.confined hw'.faults hw'.crashes u.ref
      (.recv 0 m) :=
    ⟨hstarted, by rw [hqlab]; exact hl, hp⟩
  have hstepC := CStep.env (code := M0.code p0) (decl := M0.decl p0) (hw := hw')
    hOutside
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, rfl, ?_⟩
  · have hun : CEv.untimed (.env (.recv 0 m)) = .env (.recv 0 m) := rfl
    have hro : readsOthers (M0.code p0) u (.env (.recv 0 m)) = false := rfl
    simp only [Option.map_some, hun, hro, recvLabel]
    rfl
  · exact (cstep_p0_class hf' hc' hu hstepC).1

/-- A receive step in the ideal construction has its constructor successor. -/
theorem recv_step_form {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {m : Msg} {v : CSys}
    (hstep : (impl M0 p0 h).step u (some (recvLabel m)) v) :
    v = ⟨Step.apply u.ref (.recv 0 m), u.ctl, u.uarch, u.timeline⟩ := by
  obtain ⟨e', w, hcstep, hl⟩ := hstep
  set hw' : Hw := { h with isolated := fun _ => false, wall := w } with hw'def
  have hf' : hw'.faults = false := hf
  have hc' : hw'.cpuFaults = false := hc
  cases hcstep with
  | env hout =>
      rcases outsideStep_p0_class hf' hu.1 hout with (⟨c, m', rfl, hc0, -, -⟩ | rfl | ⟨x, rfl⟩)
      · subst hc0
        have hun : CEv.untimed (.env (.recv 0 m')) = .env (.recv 0 m') := rfl
        have hro : readsOthers (M0.code p0) u (.env (.recv 0 m')) = false := rfl
        have h2 : (some (recvLabel m) : Option (CEv × Bool)) =
            some (.env (.recv 0 m'), false) :=
          hl.trans (congrArg some (Prod.ext hun hro))
        simp only [recvLabel, Option.some.injEq, Prod.mk.injEq, CEv.env.injEq, Step.recv.injEq] at h2
        obtain ⟨⟨-, rfl⟩, -⟩ := h2
        rfl
      · have hun : CEv.untimed (.env .crash) = .env .crash := rfl
        simp only [Option.map_some, hun] at hl
        have hfst := congrArg Prod.fst (Option.some.inj hl)
        simp only [recvLabel] at hfst
        cases hfst
      · have hun : CEv.untimed (.env (.writeBack x)) = .env (.writeBack x) := rfl
        simp only [Option.map_some, hun] at hl
        have hfst := congrArg Prod.fst (Option.some.inj hl)
        simp only [recvLabel] at hfst
        cases hfst
  | act hfin hout hstarted hended hinstr hexec =>
      simp only [Option.map_some, CEv.untimed] at hl
      have hfst := congrArg Prod.fst (Option.some.inj hl)
      simp only [recvLabel] at hfst
      cases hfst
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
      simp only [Option.map_some, CEv.untimed] at hl
      have hfst := congrArg Prod.fst (Option.some.inj hl)
      simp only [recvLabel] at hfst
      cases hfst
  | noise htouches =>
      simp only [Option.map_some, CEv.untimed] at hl
      have hfst := congrArg Prod.fst (Option.some.inj hl)
      simp only [recvLabel] at hfst
      cases hfst
  | glitch hfin hcpu hout hstarted hended =>
      rw [hc'] at hcpu
      cases hcpu

end Gabbro.Core.Goal
