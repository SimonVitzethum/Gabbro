module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.GuaranteesA
public import Core.Trusted.Proofs.Ideal.Lawful
public import Core.Trusted.Proofs.Ideal.IdealSound

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Machine A read through the ideal construction (`implOf`) at a family program: the
  classification of the implementation steps (labels, program counters, timing-cell
  updates), the steps that exist at the two program counters, being at the end of a unit,
  and the hoist/permutation facts; the A leg of `RefinesIdeal` for a family program is
  proved in `RefinesAPos.lean`. This is the `p0` file (`RefinesA.lean`) with the model,
  head address, send label and declared answer labels as parameters, and with a fault
  label for `p_fault`.
-/

/-- The label of the sending step of context `0` in the ideal construction. -/
def f1SendLabel (lbl ch : Nat) : CEv × Bool :=
  (.act 0 (some (.send 0 ⟨0, lbl, 0⟩ ch false none)) true 0 0 0 false, false)

/-- The label of the jumping step of context `0` at `p0` in the ideal construction. -/
def f1JumpLabel : CEv × Bool := (.act 0 none false 0 0 0 false, false)

/-- The label of a receive of context `0` in the ideal construction. -/
def f1RecvLabel (m : Msg) : CEv × Bool := (.env (.recv 0 m), false)
/-- The label of a noise step in the ideal construction. -/
def f1NoiseLabel (cell w : Nat) : CEv × Bool := (.noise cell w, false)

/-- The labels a step of machine A at a family program can carry in the ideal
    construction. -/
def f1LabelForm (lbl ch : Nat) (l : Option (CEv × Bool)) : Prop :=
  l = some (f1SendLabel lbl ch) ∨ l = some f1JumpLabel ∨
  (∃ m, l = some (.env (.recv 0 m), false)) ∨
  l = some (.env .crash, false) ∨ (∃ x, l = some (.env (.writeBack x), false)) ∨
  (∃ pc n sc ds, l = some (.spec 0 pc n 0 0 sc ds, false)) ∨
  (∃ cell w, l = some (f1NoiseLabel cell w)) ∨
  ∃ fl fv, l = some (.env (.fault fl fv), false)

theorem impl_actor_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some (f1SendLabel lbl ch)) = some 0 := rfl

theorem impl_actor_jump {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some f1JumpLabel) = some 0 := rfl

theorem impl_actor_noise {M : CodeModel} {p : String} {h : Hw} {u : CSys} {cell w : Nat} :
    (impl M p h).actor u (some (f1NoiseLabel cell w)) = none := rfl

theorem impl_actor_recv {M : CodeModel} {p : String} {h : Hw} {u : CSys} {m : Msg} :
    (impl M p h).actor u (some (.env (.recv 0 m), false)) = none := rfl

theorem impl_actor_crash {M : CodeModel} {p : String} {h : Hw} {u : CSys} :
    (impl M p h).actor u (some (.env .crash, false)) = none := rfl

theorem impl_actor_writeBack {M : CodeModel} {p : String} {h : Hw} {u : CSys} {x : Nat} :
    (impl M p h).actor u (some (.env (.writeBack x), false)) = none := rfl

theorem impl_actor_spec {M : CodeModel} {p : String} {h : Hw} {u : CSys} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M p h).actor u (some (.spec 0 pc n 0 0 sc ds, false)) = none := rfl

/-- A fault label has no actor in the ideal construction. -/
theorem impl_actor_fault {M : CodeModel} {p : String} {h : Hw} {u : CSys} {l v : Nat} :
    (impl M p h).actor u (some (.env (.fault l v), false)) = none := rfl

theorem impl_visible_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} : (impl M p h).visible (some (f1SendLabel lbl ch)) = true := rfl

theorem impl_visible_jump {M : CodeModel} {p : String} {h : Hw} : (impl M p h).visible (some f1JumpLabel) = false := rfl

theorem impl_visible_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).visible (some (f1NoiseLabel cell w)) = true := rfl

theorem impl_visible_recv {M : CodeModel} {p : String} {h : Hw} {m : Msg} :
    (impl M p h).visible (some (.env (.recv 0 m), false)) = true := rfl

theorem impl_visible_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).visible (some (.env .crash, false)) = true := rfl

theorem impl_visible_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).visible (some (.env (.writeBack x), false)) = true := rfl

theorem impl_visible_spec {M : CodeModel} {p : String} {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M p h).visible (some (.spec 0 pc n 0 0 sc ds, false)) = false := rfl

/-- A fault label is not visible in the ideal construction. -/
theorem impl_visible_fault {M : CodeModel} {p : String} {h : Hw} {l v : Nat} :
    (impl M p h).visible (some (.env (.fault l v), false)) = false := rfl

theorem impl_error_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} : (impl M p h).error (some (f1SendLabel lbl ch)) = false := rfl

theorem impl_error_jump {M : CodeModel} {p : String} {h : Hw} : (impl M p h).error (some f1JumpLabel) = false := rfl

theorem impl_error_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).error (some (f1NoiseLabel cell w)) = false := rfl

theorem impl_error_recv {M : CodeModel} {p : String} {h : Hw} {m : Msg} :
    (impl M p h).error (some (.env (.recv 0 m), false)) = false := rfl

theorem impl_error_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).error (some (.env .crash, false)) = false := rfl

theorem impl_error_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).error (some (.env (.writeBack x), false)) = false := rfl

theorem impl_error_spec {M : CodeModel} {p : String} {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M p h).error (some (.spec 0 pc n 0 0 sc ds, false)) = false := rfl

/-- A fault label is an error in the ideal construction. -/
theorem impl_error_fault {M : CodeModel} {p : String} {h : Hw} {l v : Nat} :
    (impl M p h).error (some (.env (.fault l v), false)) = true := rfl

theorem impl_probe_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} : (impl M p h).probe (some (f1SendLabel lbl ch)) = none := rfl

theorem impl_probe_jump {M : CodeModel} {p : String} {h : Hw} : (impl M p h).probe (some f1JumpLabel) = none := rfl

theorem impl_probe_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).probe (some (f1NoiseLabel cell w)) = none := rfl

theorem impl_probe_recv {M : CodeModel} {p : String} {h : Hw} {m : Msg} :
    (impl M p h).probe (some (.env (.recv 0 m), false)) = none := rfl

theorem impl_probe_spec {M : CodeModel} {p : String} {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M p h).probe (some (.spec 0 pc n 0 0 sc ds, false)) = some 0 := rfl

theorem impl_probe_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).probe (some (.env .crash, false)) = none := rfl

theorem impl_probe_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).probe (some (.env (.writeBack x), false)) = none := rfl

theorem impl_shown_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} : (impl M p h).shown (some (f1SendLabel lbl ch)) = true := rfl

theorem impl_shown_jump {M : CodeModel} {p : String} {h : Hw} : (impl M p h).shown (some f1JumpLabel) = false := rfl

theorem impl_shown_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).shown (some (f1NoiseLabel cell w)) = true := rfl

theorem impl_shown_recv {M : CodeModel} {p : String} {h : Hw} {m : Msg} :
    (impl M p h).shown (some (.env (.recv 0 m), false)) = true := rfl

theorem impl_shown_crash {M : CodeModel} {p : String} {h : Hw} :
    (impl M p h).shown (some (.env .crash, false)) = true := rfl

theorem impl_shown_writeBack {M : CodeModel} {p : String} {h : Hw} {x : Nat} :
    (impl M p h).shown (some (.env (.writeBack x), false)) = true := rfl

theorem impl_shown_spec {M : CodeModel} {p : String} {h : Hw} {pc n : Nat} {sc : List TChoice} {ds : Nat} :
    (impl M p h).shown (some (.spec 0 pc n 0 0 sc ds, false)) = true := rfl

/-- A fault label is shown in the ideal construction (it is an error step). -/
theorem impl_shown_fault {M : CodeModel} {p : String} {h : Hw} {l v : Nat} :
    (impl M p h).shown (some (.env (.fault l v), false)) = true := rfl

theorem impl_peek_form {M : CodeModel} {p : String} {h : Hw} {l : Option (CEv × Bool)} :
    (impl M p h).peek l = false := rfl

theorem impl_mid_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} {u : CSys} {c : Nat} :
    (impl M p h).midCan u (some (f1SendLabel lbl ch)) c = false := rfl

theorem impl_mid_jump {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c : Nat} :
    (impl M p h).midCan u (some f1JumpLabel) c = false := rfl

theorem impl_mid_crash {M : CodeModel} {p : String} {h : Hw} {u : CSys} {c : Nat} :
    (impl M p h).midCan u (some (.env .crash, false)) c = false := rfl

theorem impl_mid_spec {M : CodeModel} {p : String} {h : Hw} {u : CSys} {pc n : Nat} {sc : List TChoice} {ds : Nat} {c : Nat} :
    (impl M p h).midCan u (some (.spec 0 pc n 0 0 sc ds, false)) c = false := rfl

theorem impl_forces_recv {M : CodeModel} {p : String} {h : Hw} {m : Msg} :
    (impl M p h).forces (some (f1RecvLabel m)) = none := rfl

theorem impl_endsAll_recv {M : CodeModel} {p : String} {h : Hw} {m : Msg} :
    (impl M p h).endsAll (some (f1RecvLabel m)) = false := rfl

/-- A context with an open unit is started. -/
theorem openUnitA_started {code : Code} {decl : Decl} {hw : Hw} {s : CSys} {c : Nat}
    (hopen : openUnitA code decl hw s c) : s.ref.started c = true := by
  obtain ⟨e', w, v, hstep, r, vis, d, cell, wt, _rd, rfl, -⟩ := hopen
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec => exact hstarted

theorem impl_forces_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} : (impl M p h).forces (some (f1SendLabel lbl ch)) = none := rfl

theorem impl_forces_jump {M : CodeModel} {p : String} {h : Hw} : (impl M p h).forces (some f1JumpLabel) = none := rfl

theorem impl_forces_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).forces (some (f1NoiseLabel cell w)) = none := rfl

theorem impl_endsAll_send {M : CodeModel} {p : String} {lbl ch : Nat} {h : Hw} : (impl M p h).endsAll (some (f1SendLabel lbl ch)) = false := rfl

theorem impl_endsAll_jump {M : CodeModel} {p : String} {h : Hw} : (impl M p h).endsAll (some f1JumpLabel) = false := rfl

theorem impl_endsAll_noise {M : CodeModel} {p : String} {h : Hw} {cell w : Nat} :
    (impl M p h).endsAll (some (f1NoiseLabel cell w)) = false := rfl

/-- The program counter of context `0` is not final at an invariant state: context `0` is
    started and has not ended. -/
theorem f1_not_codeFinal {d : Decl} {head : Nat} {qlab : Nat → Nat}
    (hout : ∀ c, d.outside c = false) {u : CSys} (hu : f1AInv head qlab u) :
    ¬ CodeFinal d u := by
  intro hfin
  have hst : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hend := hfin 0 hst (hout 0)
  rw [hu.1.2.1 0] at hend
  cases hend

/-- The control of context `0` at an invariant state has every register empty and zero (the
    `atJoin` facts at register `0`). -/
theorem f1_atJoin_reg0 {C : Code} {head : Nat} {qlab : Nat → Nat} {u : CSys}
    (hu : f1AInv head qlab u) :
    ((u.ctl 0).atJoin C).reg 0 = 0 ∧
    ((u.ctl 0).atJoin C).lab 0 = 0 ∧
    ((u.ctl 0).atJoin C).ctlLab = 0 := by
  have hctl0 : (u.ctl 0).ctl = [] := (hu.2.2.2 0 0).2.2.2.2.2.2.2.2
  have haj := ctl_atJoin_fields hctl0 C
  refine ⟨(haj.2.1 0).trans (hu.2.2.2 0 0).1, (haj.2.2.1 0).trans (hu.2.2.2 0 0).2.1, ?_⟩
  simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]

/-- The sending step of context `0` exists at program counter `0` in the ideal construction. -/
theorem f1_send_step_exists {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head) :
    ∃ v, (impl M p h).step u (some (f1SendLabel lbl ch)) v ∧ (v.ctl 0).pc = head + 1 ∧ f1AInv head qlab v ∧
      v.uarch = upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 lbl ch false none)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code p)).next)
            (.send 0 0 lbl ch false none))) := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M.code p).instr (u.ctl 0).pc = some (.send 0 0 lbl ch false none) := by
    rw [hpc]
    simp only [hInstrF, ↓reduceIte]
  have hexec := Exec.send (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M.code p))
    (d := hw'.dur (.send 0 0 lbl ch false none) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 0 lbl ch false none)))
    (tl := u.wallTimeline) 0 0 lbl ch false none
  have hstepC := CStep.act (code := M.code p) (decl := M.decl p) (hw := hw')
    (f1_not_codeFinal hout hu) (hout 0) hstarted (hu.1.2.1 0) hinstr hexec
  obtain ⟨hregA, hlabA, hctlLabA⟩ := f1_atJoin_reg0 (C := M.code p) hu
  have haj := ctl_atJoin_fields (hu.2.2.2 0 0).2.2.2.2.2.2.2.2 (M.code p)
  have hro : ∀ (m : Msg) (au : Option Msg) (rel vv : Bool) (d cell w : Nat) (rd : Bool),
      readsOthers (M.code p) u (.act 0 (some (.send 0 m ch rel au)) vv d cell w rd) = false :=
    fun m au rel vv d cell w rd => rfl
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Option.map_some, CEv.untimed, Option.map_some, Step.untimed, f1SendLabel, hro]
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, joinLabel, Nat.or_zero,
      authMsg, visibleTo, Bool.false_eq_true, ite_false]
    rfl
  · simp only [upd, ↓reduceIte]
    show ((u.ctl 0).atJoin (M.code p)).pc + 1 = head + 1
    rw [haj.1, hpc]
  · exact (cstep_f1_class hc' hInstr hentry hout hqlab hu hstepC).1
  · rfl

/-- The jumping step of context `0` exists at program counter `1` in the ideal construction. -/
theorem f1_jump_step_exists {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) :
    ∃ v, (impl M p h).step u (some f1JumpLabel) v ∧ (v.ctl 0).pc = head ∧ f1AInv head qlab v ∧
      v.uarch = upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump head)
          (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) (.jump head))) := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M.code p).instr (u.ctl 0).pc = some (.jump head) := by
    rw [hpc, hInstrF]
    simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
  have hexec := Exec.jump (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M.code p))
    (d := hw'.dur (.jump head) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump head)))
    (tl := u.wallTimeline) head
  have hstepC := CStep.act (code := M.code p) (decl := M.decl p) (hw := hw')
    (f1_not_codeFinal hout hu) (hout 0) hstarted (hu.1.2.1 0) hinstr hexec
  have hinstr1 : (M.code p).instr (head + 1) = some (.jump head) := by
    rw [hInstrF]
    simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Option.map_some, CEv.untimed, Option.map_none, f1JumpLabel, Instr.readsArrival,
      visibleTo]
    have hro : readsOthers (M.code p) u (.act 0 none false
        (hw'.dur (.jump head) (u.uarch (hw'.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.jump head))) (hw'.timingCell (u.ref.dom 0))
        (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump head)
          (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) (.jump head))) false) =
        false := by
      simp only [readsOthers, hpc, hinstr1]
    rw [hro]
    rfl
  · show (upd u.ctl 0 ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) 0).pc = head
    rw [updAtSelf]
  · exact (cstep_f1_class hc' hInstr hentry hout hqlab hu hstepC).1
  · rfl

/-- The noise step at a touched cell exists in the ideal construction. -/
theorem f1_noise_step_exists {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) {cell w : Nat} (ht : h.outsideTouches cell = true) :
    ∃ v, (impl M p h).step u (some (f1NoiseLabel cell w)) v ∧
      v = ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩ ∧ f1AInv head qlab v := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hc' : hw'.cpuFaults = false := hc
  have ht' : hw'.outsideTouches cell = true := ht
  have hstepC := CStep.noise (code := M.code p) (decl := M.decl p) (hw := hw')
    (u := u) (cell := cell) (w := w) ht'
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, rfl, ?_⟩
  · have hun : CEv.untimed (.noise cell w) = .noise cell w := rfl
    have hro : readsOthers (M.code p) u (.noise cell w) = false := rfl
    simp only [Option.map_some, hun, hro, f1NoiseLabel]
    rfl
  · exact (cstep_f1_class hc' hInstr hentry hout hqlab hu hstepC).1

/-- At program counter `1` of an invariant state, context `0` has an open unit: its jump step there
    is silent. -/
theorem f1_openUnitA_pc1 {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) (hpc : (u.ctl 0).pc = head + 1) :
    openUnitA (M.code p) (M.decl p) h u 0 := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hinstr : (M.code p).instr (u.ctl 0).pc = some (.jump head) := by
    rw [hpc, hInstrF]
    simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
  have hexec := Exec.jump (hw := hw') (s := u.ref) (c := (0 : Ctx))
    (l := (u.ctl 0).atJoin (M.code p))
    (d := hw'.dur (.jump head) (u.uarch (hw'.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump head)))
    (tl := u.wallTimeline) head
  have hstepC := CStep.act (code := M.code p) (decl := M.decl p) (hw := hw')
    (f1_not_codeFinal hout hu) (hout 0) hstarted (hu.1.2.1 0) hinstr hexec
  have hinstr1 : (M.code p).instr (head + 1) = some (.jump head) := by
    rw [hInstrF]
    simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
  refine ⟨some _, fun _ => 0, _, hstepC, none, false,
    hw'.dur (.jump head) (u.uarch (hw'.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) (.jump head)),
    hw'.timingCell (u.ref.dom 0),
    hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump head)
      (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) (.jump head)), false, rfl, ?_⟩
  have hro : readsOthers (M.code p) u (.act 0 none false
      (hw'.dur (.jump head) (u.uarch (hw'.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump head))) (hw'.timingCell (u.ref.dom 0))
      (hw'.touch (u.uarch (hw'.timingCell (u.ref.dom 0))) (.jump head)
        (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin (M.code p)) with pc := head }) (.jump head))) false) =
      false := by
    simp only [readsOthers, hpc, hinstr1]
  simp only [hro, Bool.false_or]

/-- The receive step of context `0` exists in the ideal construction, with its constructor successor. -/
theorem f1_recv_step_exists {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) {m : Msg} (hl : m.label = qlab m.qid) (hp : m.payload < 2 ^ 64) :
    ∃ v, (impl M p h).step u (some (f1RecvLabel m)) v ∧
      v = ⟨Step.apply u.ref (.recv 0 m), u.ctl, u.uarch, u.timeline⟩ ∧ f1AInv head qlab v := by
  set hw' : Hw := { h with isolated := fun _ => false, wall := fun _ => 0 } with hw'def
  have hc' : hw'.cpuFaults = false := hc
  have hstarted : u.ref.started 0 = true := by
    rw [hu.1.1 0]
    rfl
  have hOutside : OutsideStep (M.decl p) hw' hw'.confined hw'.faults hw'.crashes u.ref
      (.recv 0 m) :=
    ⟨hstarted, by rw [hqlab]; exact hl, hp⟩
  have hstepC := CStep.env (code := M.code p) (decl := M.decl p) (hw := hw')
    hOutside
  refine ⟨_, ⟨some _, fun _ => 0, hstepC, ?_⟩, rfl, ?_⟩
  · have hun : CEv.untimed (.env (.recv 0 m)) = .env (.recv 0 m) := rfl
    have hro : readsOthers (M.code p) u (.env (.recv 0 m)) = false := rfl
    simp only [Option.map_some, hun, hro, f1RecvLabel]
    rfl
  · exact (cstep_f1_class hc' hInstr hentry hout hqlab hu hstepC).1

/-- A receive step in the ideal construction has its constructor successor. -/
theorem f1_recv_step_form {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {h : Hw} (hc : h.cpuFaults = false)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (houtD : ∀ c, (M.decl p).outside c = false) (hqlab : ∀ q, (M.decl p).qlabel q = qlab q)
    {u : CSys} (hu : f1AInv head qlab u) {m : Msg} {v : CSys}
    (hstep : (impl M p h).step u (some (f1RecvLabel m)) v) :
    v = ⟨Step.apply u.ref (.recv 0 m), u.ctl, u.uarch, u.timeline⟩ := by
  obtain ⟨e', w, hcstep, hl⟩ := hstep
  set hw' : Hw := { h with isolated := fun _ => false, wall := w } with hw'def
  have hc' : hw'.cpuFaults = false := hc
  cases hcstep with
  | env hout =>
      rcases outsideStep_f1_class houtD hqlab hu.1 hout with (⟨c, m', rfl, hc0, -, -⟩ | rfl | ⟨x, rfl⟩ | ⟨l, v, rfl, -⟩ | ⟨x, rfl⟩)
      · subst hc0
        have hun : CEv.untimed (.env (.recv 0 m')) = .env (.recv 0 m') := rfl
        have hro : readsOthers (M.code p) u (.env (.recv 0 m')) = false := rfl
        have h2 : (some (f1RecvLabel m) : Option (CEv × Bool)) =
            some (.env (.recv 0 m'), false) :=
          hl.trans (congrArg some (Prod.ext hun hro))
        simp only [f1RecvLabel, Option.some.injEq, Prod.mk.injEq, CEv.env.injEq, Step.recv.injEq] at h2
        obtain ⟨⟨-, rfl⟩, -⟩ := h2
        rfl
      · have hun : CEv.untimed (.env .crash) = .env .crash := rfl
        simp only [Option.map_some, hun] at hl
        have hfst := congrArg Prod.fst (Option.some.inj hl)
        simp only [f1RecvLabel] at hfst
        cases hfst
      · have hun : CEv.untimed (.env (.writeBack x)) = .env (.writeBack x) := rfl
        simp only [Option.map_some, hun] at hl
        have hfst := congrArg Prod.fst (Option.some.inj hl)
        simp only [f1RecvLabel] at hfst
        cases hfst
      · have hun : CEv.untimed (.env (.fault l v)) = .env (.fault l v) := rfl
        simp only [Option.map_some, hun] at hl
        have hfst := congrArg Prod.fst (Option.some.inj hl)
        simp only [f1RecvLabel] at hfst
        cases hfst
      · have hun : CEv.untimed (.env (.drainDev x)) = .env (.drainDev x) := rfl
        simp only [Option.map_some, hun] at hl
        have hfst := congrArg Prod.fst (Option.some.inj hl)
        simp only [f1RecvLabel] at hfst
        cases hfst
  | act hfin hout hstarted hended hinstr hexec =>
      simp only [Option.map_some, CEv.untimed] at hl
      have hfst := congrArg Prod.fst (Option.some.inj hl)
      simp only [f1RecvLabel] at hfst
      cases hfst
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
      simp only [Option.map_some, CEv.untimed] at hl
      have hfst := congrArg Prod.fst (Option.some.inj hl)
      simp only [f1RecvLabel] at hfst
      cases hfst
  | noise htouches =>
      simp only [Option.map_some, CEv.untimed] at hl
      have hfst := congrArg Prod.fst (Option.some.inj hl)
      simp only [f1RecvLabel] at hfst
      cases hfst
  | glitch hfin hcpu hout hstarted hended =>
      rw [hc'] at hcpu
      cases hcpu

end Gabbro.Core.Goal.M1.FamB
