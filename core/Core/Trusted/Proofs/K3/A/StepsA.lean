module

public import Core.Trusted.Proofs.K3.RunsA
public import Core.Trusted.Runs.Flow

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Shared step constructions for the machine-A legs of `p0` (assignment K3-A5a): from an invariant
  state the send at address `0` and the jump at address `1` are steps of machine A under every
  hardware choice (the classification of `RunsA` supplies the invariant of the successor), an
  acting step is a send or a jump of context `0`, and the steps of a trace keep the invariant and
  a zero-tainted shadow. The lemmas here are the step facts the progress, effects and portability
  legs over A are assembled from.
-/

/-- An invariant state is not final: context `0` has started and not ended. -/
theorem p0_not_codeFinal {u : CSys} (hu : P0Inv u) : ¬ CodeFinal (M0.decl p0) u := by
  intro hfin
  have hstarted : u.ref.started 0 = true := (hu.1.1 0).trans rfl
  have hended := hfin 0 hstarted (p0_declAt.1 0)
  rw [hu.1.2.1 0] at hended
  cases hended

/-- Context `0` has started in an invariant state. -/
theorem p0_started_zero {u : CSys} (hu : P0Inv u) : u.ref.started 0 = true :=
  (hu.1.1 0).trans rfl

/-- The send step of context `0` from an invariant state at address `0`: it is a step of machine
    A, the successor keeps the invariant and stands at address `1`. -/
theorem send_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 0) :
    ∃ d cell w v, CStep (M0.code p0) (M0.decl p0) h u
        (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w)) v ∧
      P0Inv v ∧ (v.ctl 0).pc = 1 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have haj := ctl_atJoin_fields hctl0 (M0.code p0)
  have hregA : ((u.ctl 0).atJoin (M0.code p0)).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
  have hlabA : ((u.ctl 0).atJoin (M0.code p0)).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
  have hctlLabA : ((u.ctl 0).atJoin (M0.code p0)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.send 0 0 0 0 false none) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M0.code p0))
      (h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send 0 0 0 0 false none))) u.wallTimeline
      (.send 0 0 0 0 false none)
      (some (.send 0 ⟨((u.ctl 0).atJoin (M0.code p0)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (M0.code p0)).lab 0))
          (if false && ((u.ctl 0).atJoin (M0.code p0)).rel 0 then 0
            else ((u.ctl 0).atJoin (M0.code p0)).lab 0))
          (((u.ctl 0).atJoin (M0.code p0)).ctlLab),
        ((u.ctl 0).atJoin (M0.code p0)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (M0.code p0)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (M0.code p0)) none)))
      (((u.ctl 0).atJoin (M0.code p0)).next) :=
    Exec.send 0 0 0 0 false none
  have hstep0 := CStep.act (p0_not_codeFinal ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (p0_declAt.1 0) (p0_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hr : (some (.send 0 ⟨((u.ctl 0).atJoin (M0.code p0)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (M0.code p0)).lab 0))
          (if false && ((u.ctl 0).atJoin (M0.code p0)).rel 0 then 0
            else ((u.ctl 0).atJoin (M0.code p0)).lab 0))
          (((u.ctl 0).atJoin (M0.code p0)).ctlLab),
        ((u.ctl 0).atJoin (M0.code p0)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (M0.code p0)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (M0.code p0)) none)) : Option Step) =
      some (.send 0 ⟨0, 0, 0⟩ 0 false none) := by
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
      joinLabel_zero_zero, authMsg, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 0 ⟨((u.ctl 0).atJoin (M0.code p0)).reg 0,
        joinLabel (joinLabel (joinLabel 0 (((u.ctl 0).atJoin (M0.code p0)).lab 0))
          (if false && ((u.ctl 0).atJoin (M0.code p0)).rel 0 then 0
            else ((u.ctl 0).atJoin (M0.code p0)).lab 0))
          (((u.ctl 0).atJoin (M0.code p0)).ctlLab),
        ((u.ctl 0).atJoin (M0.code p0)).reg 0⟩ 0
        (false && ((u.ctl 0).atJoin (M0.code p0)).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin (M0.code p0)) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_p0_class hf hc ⟨href, hpcInv, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 1
  rw [haj.1, hpc]

/-- The jump step of context `0` from an invariant state at address `1`: it is a step of machine
    A through control only, the successor keeps the invariant and stands at address `0`. -/
theorem jump_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 1) :
    ∃ d cell w v, CStep (M0.code p0) (M0.decl p0) h u
        (some (.act 0 none false d cell w)) v ∧
      P0Inv v ∧ (v.ctl 0).pc = 0 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.jump 0) := by
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M0.code p0))
      (h.dur (.jump 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump 0))) u.wallTimeline
      (.jump 0) none { ((u.ctl 0).atJoin (M0.code p0)) with pc := 0 } :=
    Exec.jump 0
  have hstep0 := CStep.act (p0_not_codeFinal ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (p0_declAt.1 0) (p0_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_p0_class hf hc ⟨href, hpcInv, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]

/-- From an invariant state no step at `p0` is final, and context `0` can always act: at address
    `0` by the send, at address `1` by the jump. -/
theorem p0_enabled_zero {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) : Enabled (M0.code p0) (M0.decl p0) h u 0 := by
  obtain (hpc | hpc) := hu.2.1
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hc hu hpc
    exact ⟨some (.send 0 ⟨0, 0, 0⟩ 0 false none), true, d, cell, w, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump_step_p0 hf hc hu hpc
    exact ⟨none, false, d, cell, w, v, hstep⟩

/-- An acting step from an invariant state at `p0` is the send of context `0` at address `0`
    (visible) or the jump of context `0` at address `1` (control only). -/
theorem act_form_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {e : Option CEv} {v : CSys}
    (hs : CStep (M0.code p0) (M0.decl p0) h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat}
    (he : e = some (.act c r vv d cell w)) :
    c = 0 ∧ (((u.ctl 0).pc = 0 ∧ r = some (.send 0 ⟨0, 0, 0⟩ 0 false none) ∧ vv = true) ∨
      ((u.ctl 0).pc = 1 ∧ r = none ∧ vv = false)) := by
  obtain ⟨-, hev, -⟩ := cstep_p0_class hf hc hu hs
  rw [he] at hev
  rcases hev with hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -⟩ := h1
    exact ⟨hc0, Or.inl ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨_, h1, -, -⟩ := hcase
    cases h1
  · cases hcase
  · obtain ⟨_, h1⟩ := hcase
    cases h1
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := hcase
    cases h1
  · obtain ⟨_, _, h1⟩ := hcase
    cases h1

/-- The jump back: an acting step of context `0` at address `1` (control only) lands at
    address `0`. -/
theorem act_jump_pc_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : P0Inv u) {d cell w : Nat}
    (hs : CStep (M0.code p0) (M0.decl p0) h u (some (.act 0 none false d cell w)) v)
    : (v.ctl 0).pc = 0 := by
  obtain ⟨-, hform⟩ := act_form_p0 hf hc hu hs rfl
  rcases hform with ⟨-, hr, -⟩ | ⟨-, -, -⟩
  · cases hr
  · cases hs with
    | act hfin hout hstarted hended hinstr hexec =>
      obtain (⟨-, hcontra⟩ | ⟨-, rfl⟩) := p0_code_instr_cases _ _ hinstr
      · cases hexec
      · cases hexec
        simp only [upd, ↓reduceIte]

/-- A step that is no acting step of context `0` and no crash keeps the address of context `0`:
    a receive or write-back of the environment, a transient run and noise change no control of
    context `0`, and a crash (which resets it) is excluded. -/
theorem pc_preserved_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : P0Inv u) {e : Option CEv}
    (hs : CStep (M0.code p0) (M0.decl p0) h u e v)
    (hnoact : ∀ r vv d cell w, e ≠ some (.act 0 r vv d cell w))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := p0_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    exact (hnoact _ _ _ _ _ rfl).elim
  | env hfin hout =>
    rename_i r
    rcases outsideStep_p0_class hf href hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · show (afterOutside (M0.code p0) (.recv c m) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · exact (hnocrash rfl).elim
    · show (afterOutside (M0.code p0) (.writeBack l) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    rfl
  | noise hfin htouches =>
    rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal
