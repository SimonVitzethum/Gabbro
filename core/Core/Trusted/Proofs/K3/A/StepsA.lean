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

/-- The write step of context `0` from an invariant state at address `3`: it is a step of
    machine A through control only, the successor keeps the invariant and stands at `4`. -/
theorem const_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 3) :
    ∃ d cell w v, CStep (M0.code p0) (M0.decl p0) h u
        (some (.act 0 none false d cell w false)) v ∧
      P0Inv v ∧ (v.ctl 0).pc = 4 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.const 0 0) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M0.code p0))
      (h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 0 0))) u.wallTimeline
      (.const 0 0) none
      ((((u.ctl 0).atJoin (M0.code p0)).set 0 0
        (((u.ctl 0).atJoin (M0.code p0)).ctlLab)).next) :=
    Exec.const 0 0
  have hstep0 := CStep.act (p0_not_codeFinal ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (p0_declAt.1 0) (p0_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0, (cstep_p0_class hf hc ⟨href, hpcInv, hpcOther, hctlInv⟩ hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 4
  have haj := ctl_atJoin_fields hctl0 (M0.code p0)
  rw [haj.1, hpc]

/-- The send step of context `0` from an invariant state at address `4`: it is a step of machine
    A, the successor keeps the invariant and stands at address `5`. -/
theorem send_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 4) :
    ∃ d cell w v, CStep (M0.code p0) (M0.decl p0) h u
        (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false)) v ∧
      P0Inv v ∧ (v.ctl 0).pc = 5 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have haj := ctl_atJoin_fields hctl0 (M0.code p0)
  have hregA : ((u.ctl 0).atJoin (M0.code p0)).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
  have hlabA : ((u.ctl 0).atJoin (M0.code p0)).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
  have hctlLabA : ((u.ctl 0).atJoin (M0.code p0)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.send 0 0 0 0 false none) := by
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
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
  show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 5
  rw [haj.1, hpc]

/-- The jump step of context `0` from an invariant state at address `1`: it is a step of machine
    A through control only, the successor keeps the invariant and stands at address `0`. -/
theorem jump_step_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) (hpc : (u.ctl 0).pc = 5) :
    ∃ d cell w v, CStep (M0.code p0) (M0.decl p0) h u
        (some (.act 0 none false d cell w false)) v ∧
      P0Inv v ∧ (v.ctl 0).pc = 3 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have hinstr : (M0.code p0).instr (u.ctl 0).pc = some (.jump 3) := by
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
      ↓reduceIte, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M0.code p0))
      (h.dur (.jump 3) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump 3))) u.wallTimeline
      (.jump 3) none { ((u.ctl 0).atJoin (M0.code p0)) with pc := 3 } :=
    Exec.jump 3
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
  obtain (hpc | hpc | hpc) := hu.2.1
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := const_step_p0 hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hc hu hpc
    exact ⟨some (.send 0 ⟨0, 0, 0⟩ 0 false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := jump_step_p0 hf hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩

/-- An acting step from an invariant state at `p0` is the write of context `0` at address `3`
    (control only), the send at address `4` (visible) or the jump at address `5`. -/
theorem act_form_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : P0Inv u) {e : Option CEv} {v : CSys}
    (hs : CStep (M0.code p0) (M0.decl p0) h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act c r vv d cell w rd)) :
    c = 0 ∧ (((u.ctl 0).pc = 3 ∧ r = none ∧ vv = false) ∨
      ((u.ctl 0).pc = 4 ∧ r = some (.send 0 ⟨0, 0, 0⟩ 0 false none) ∧ vv = true) ∨
      ((u.ctl 0).pc = 5 ∧ r = none ∧ vv = false)) := by
  obtain ⟨-, hev, -⟩ := cstep_p0_class hf hc hu hs
  rw [he] at hev
  rcases hev with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inl ⟨hpc, hr, hvv⟩)⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inl ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr (Or.inr ⟨hpc, hr, hvv⟩)⟩
  · obtain ⟨_, h1, -, -⟩ := hcase
    cases h1
  · cases hcase
  · obtain ⟨_, h1⟩ := hcase
    cases h1
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := hcase
    cases h1
  · obtain ⟨_, _, h1⟩ := hcase
    cases h1

/-- The write step: an acting step of context `0` at address `3` (control only) lands at
    address `4`. -/
theorem act_const_pc_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : P0Inv u) (hpc3 : (u.ctl 0).pc = 3) {d cell w : Nat} {rd : Bool}
    (hs : CStep (M0.code p0) (M0.decl p0) h u (some (.act 0 none false d cell w rd)) v)
    : (v.ctl 0).pc = 4 := by
  obtain ⟨-, hform⟩ := act_form_p0 hf hc hu hs rfl
  rcases hform with ⟨-, -, -⟩ | ⟨-, hr, -⟩ | ⟨hpc5, -, -⟩
  · cases hs with
    | act hfin hout hstarted hended hinstr hexec =>
      obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) := p0_code_instr_cases _ _ hinstr
      · cases hexec
        show (u.ctl 0).pc + 1 = 4
        rw [hpc3]
      · cases hexec
      · omega
  · cases hr
  · omega

/-- The jump back: an acting step of context `0` at address `5` (control only) lands at
    address `3`. -/
theorem act_jump_pc_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : P0Inv u) (hpc5 : (u.ctl 0).pc = 5) {d cell w : Nat} {rd : Bool}
    (hs : CStep (M0.code p0) (M0.decl p0) h u (some (.act 0 none false d cell w rd)) v)
    : (v.ctl 0).pc = 3 := by
  obtain ⟨-, hform⟩ := act_form_p0 hf hc hu hs rfl
  rcases hform with ⟨hpc3, -, -⟩ | ⟨-, hr, -⟩ | ⟨-, -, -⟩
  · omega
  · cases hr
  · cases hs with
    | act hfin hout hstarted hended hinstr hexec =>
      obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) := p0_code_instr_cases _ _ hinstr
      · omega
      · cases hexec
      · cases hexec
        simp only [upd, ↓reduceIte]

/-- A step that is no acting step of context `0` and no crash keeps the address of context `0`:
    a receive or write-back of the environment, a transient run and noise change no control of
    context `0`, and a crash (which resets it) is excluded. -/
theorem pc_preserved_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : P0Inv u) {e : Option CEv}
    (hs : CStep (M0.code p0) (M0.decl p0) h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 0 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := p0_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    exact (hnoact _ _ _ _ _ _ rfl).elim
  | env hout =>
    rename_i r
    rcases outsideStep_p0_class hf href hout with (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩)
    · show (afterOutside (M0.code p0) (.recv c m) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · exact (hnocrash rfl).elim
    · show (afterOutside (M0.code p0) (.writeBack l) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    rfl
  | noise htouches =>
    rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- The state before a step of a consed trace: the successor state before the same index of the
    tail. -/
theorem preState_cons_succ (u0 : CSys) (e : Option CEv) (v : CSys)
    (tr : List (Option CEv × CSys)) (k : Nat) :
    preState u0 ((e, v) :: tr) (k + 1) = preState v tr k := by
  cases k with
  | zero =>
    simp only [preState, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  | succ j =>
    cases hget : tr[j]? with
    | none =>
      simp only [preState, hget, List.getElem?_cons_succ, Option.map_none, Option.getD_none]
      cases hg : tr.getLast? with
      | none =>
        have hnil : tr = [] := List.getLast?_eq_none_iff.mp hg
        subst hnil
        simp only [List.getLast?_cons_cons, List.getLast?_nil, Option.map_none, Option.getD_none,
          List.getLast?_singleton, Option.map_some, Option.getD_some]
      | some p =>
        have hcons : ((e, v) :: tr).getLast? = some p := by
          cases tr with
          | nil =>
            simp only [List.getLast?_nil] at hg
            cases hg
          | cons x xs =>
            rw [List.getLast?_cons_cons]
            exact hg
        simp only [hcons, hg, Option.map_some, Option.getD_some]
    | some q =>
      simp only [preState, hget, List.getElem?_cons_succ, Option.map_some, Option.getD_some]

/-- The step at index `k` of a trace of `p0` starts in the state before it, and the invariant
    holds before it and after it. -/
theorem trace_step_at_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u0 : CSys} {tr : List (Option CEv × CSys)},
      Trace (M0.step p0 h) u0 tr → P0Inv u0 → ∀ k e v, tr[k]? = some (e, v) →
        M0.step p0 h (preState u0 tr k) e v ∧ P0Inv (preState u0 tr k) ∧ P0Inv v := by
  intro u0 tr htr
  induction htr with
  | nil s =>
    intro _ k e v hk
    simp only [List.getElem?_nil] at hk
    cases hk
  | cons hstep _ ih =>
    rename_i s0 v0 e0 tr' htr'
    intro hu k e v hk
    have hv0 : P0Inv v0 := (cstep_p0_class hf hc hu hstep).1
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hstep, hu, hv0⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hk
      have hpre : preState s0 ((e0, v0) :: tr') (j + 1) = preState v0 tr' j :=
        preState_cons_succ s0 e0 v0 tr' j
      obtain ⟨hstep', hpreInv, hv⟩ := ih hv0 j e v hk
      rw [hpre]
      exact ⟨hstep', hpreInv, hv⟩

/-- A shadow with no taint: every register label and answer list is empty, no handle register is
    tainted and no branch is open. -/
def ShadowInv (sh : Shadow Msg) : Prop :=
  (∀ r, sh.lab r = 0) ∧ (∀ r, sh.capLab r = 0) ∧ (∀ r, sh.ans r = []) ∧
    (∀ r, sh.capAns r = []) ∧ sh.ctl = []

/-- The empty shadow is untainted. -/
theorem shadowInv_empty : ShadowInv Shadow.empty :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Closing the branches at an address keeps a shadow untainted. -/
theorem shadowInv_at {sh : Shadow Msg} (h : ShadowInv sh) (pc : Nat) :
    ShadowInv (sh.at pc) := by
  obtain ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ := h
  exact ⟨hlab, hcapLab, hans, hcapAns, by simp only [Shadow.at, hctl, List.filter_nil]⟩

/-- The shadow a crash leaves of an untainted shadow is untainted. -/
theorem shadowInv_keepDur {sh : Shadow Msg} (h : ShadowInv sh) (inDur : Nat → Bool) :
    ShadowInv (sh.keepDur inDur) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- A write, send or jump step of the shadow: the write's destination label is `0` (`post` at
    its register, by hypothesis for the machine's own label) and its input label is `0`, the
    send and jump write no register, a handle register or an open branch, so an untainted shadow
    stays untainted. -/
theorem shadowInv_step_p0 {sh : Shadow Msg} (h : ShadowInv sh) {pc : Nat}
    {ins : Instr} (hins : ins = .const 0 0 ∨ ins = .send 0 0 0 0 false none ∨ ins = .jump 3)
    (join : Option Nat) (post : Reg → Nat) (postCap : Reg → Nat) (msgAns : Reg → List Msg)
    (took : Option (Nat × Option Msg)) (words : List Nat) (tookLab freeLab : Nat) (ph : Msg) (phQ : Nat)
    (hpost : ∀ q ∈ ins.flow.1, post q = 0) (hlb : (sh.at pc).inLab ins = 0) :
    ShadowInv (sh.step pc ins join post postCap msgAns took words tookLab freeLab ph phQ) := by
  obtain ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ := h
  have hat := shadowInv_at ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ pc
  rcases hins with rfl | rfl | rfl
  · refine ⟨fun q => ?_, hat.2.1, fun q => ?_, hat.2.2.2.1, hat.2.2.2.2⟩
    · by_cases hq : q ∈ (Instr.const 0 0).flow.1
      · have hq0 : q = 0 := by
          simp only [Instr.flow, List.mem_singleton] at hq
          exact hq
        subst hq0
        simp only [Shadow.step, Instr.flow, List.mem_singleton, ↓reduceIte]
        rw [hlb, hpost 0 (List.mem_singleton_self 0), Nat.or_zero]
      · have hq0 : ¬ (q = 0) := by
          simp only [Instr.flow, List.mem_singleton] at hq
          exact hq
        simp only [Shadow.step, Instr.flow, List.mem_singleton, hq0, ↓reduceIte]
        exact hat.1 q
    · by_cases hq : q ∈ (Instr.const 0 0).flow.1
      · have hq0 : q = 0 := by
          simp only [Instr.flow, List.mem_singleton] at hq
          exact hq
        subst hq0
        simp only [Shadow.step, Instr.flow, Shadow.inAns, Shadow.ctlAns, hat.2.2.2.2,
          List.mem_singleton, ↓reduceIte, List.flatMap_nil, List.append_nil, Bool.false_eq_true,
          ite_false]
      · have hq0 : ¬ (q = 0) := by
          simp only [Instr.flow, List.mem_singleton] at hq
          exact hq
        simp only [Shadow.step, Instr.flow, List.mem_singleton, hq0, ↓reduceIte]
        exact hat.2.2.1 q
  · simp only [Shadow.step, Shadow.at, hctl, List.filter_nil, Instr.flow, List.mem_nil_iff,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, rfl⟩
  · simp only [Shadow.step, Shadow.at, hctl, List.filter_nil, Instr.flow, List.mem_nil_iff,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, rfl⟩

/-- Along a trace of `p0`, the invariant holds before every step and the shadow of every context
    stays untainted: the only instructions are the send and the jump, which write no register,
    and a crash restarts every shadow from the empty one; faults and register faults do not
    occur on fault-free hardware. -/
theorem trace_preState_shadowInv_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {tr : List (Option CEv × CSys)} (htr : Trace (M0.step p0 h) (M0.init p0) tr) :
    ∀ k, k ≤ tr.length →
      P0Inv (preState (M0.init p0) tr k) ∧
        ∀ c, ShadowInv (shadowOf (M0.code p0) (M0.init p0) tr k c) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨p0Inv_init, fun _ => shadowInv_empty⟩
  | succ k ih =>
    intro hlen
    have hkle : k ≤ tr.length := Nat.le_trans (Nat.le_succ k) hlen
    obtain ⟨hinvk, hshadowk⟩ := ih hkle
    have hklt : k < tr.length := hlen
    obtain ⟨e, v, hk⟩ : ∃ e v, tr[k]? = some (e, v) := by
      cases hget : tr[k]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hget
        omega
      | some p =>
        exact ⟨p.1, p.2, rfl⟩
    obtain ⟨hstepk, -, hinvv⟩ := trace_step_at_p0 hf hc htr p0Inv_init k e v hk
    have hpre : P0Inv (preState (M0.init p0) tr (k + 1)) := by
      have hdef : preState (M0.init p0) tr (k + 1) = v := by
        simp only [preState, hk, Option.map_some, Option.getD_some]
      rw [hdef]
      exact hinvv
    refine ⟨hpre, fun c => ?_⟩
    obtain ⟨-, hform, -⟩ := cstep_p0_class hf hc hinvk hstepk
    simp only [shadowOf, hk, Option.map_some]
    rcases hform with ⟨d, cell, w, rfl, hpc0⟩ | ⟨d, cell, w, rfl, hpcC⟩ |
      ⟨d, cell, w, rfl, hpc1⟩ |
      ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
    · by_cases hc0 : c = 0
      · subst hc0
        have hinstr : (M0.code p0).instr ((preState (M0.init p0) tr k).ctl 0).pc =
            some (.send 0 0 0 0 false none) := by
          rw [hpc0, p0_code_instr]
          simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
        simp only [hinstr, ↓reduceIte]
        refine shadowInv_step_p0 (hshadowk 0) (Or.inr (Or.inl rfl)) _ _ _ _ _ _ _ _ _ _ ?_ ?_
        · intro q hq
          simp only [Instr.flow, List.mem_nil_iff] at hq
        · simp only [Shadow.inLab, Shadow.ctlLab, Instr.flow, Shadow.at, (hshadowk 0).1,
            (hshadowk 0).2.1, (hshadowk 0).2.2.2.2, List.filter_nil, List.map_cons, List.map_nil,
            List.map_append, List.append_nil, Option.toList_none, List.foldl_cons,
            List.foldl_nil, Nat.or_zero]
      · have hne : ¬ ((0 : Ctx) = c) := fun hh => hc0 hh.symm
        simp only [hne, ↓reduceIte]
        exact hshadowk c
    · by_cases hc0 : c = 0
      · subst hc0
        have hinstr : (M0.code p0).instr ((preState (M0.init p0) tr k).ctl 0).pc =
            some (.const 0 0) := by
          rw [hpcC, p0_code_instr]
          simp only [↓reduceIte]
        simp only [hinstr, ↓reduceIte]
        refine shadowInv_step_p0 (hshadowk 0) (Or.inl rfl) _ _ _ _ _ _ _ _ _ _ ?_ ?_
        · intro q hq
          have hq0 : q = 0 := by
            simp only [Instr.flow, List.mem_singleton] at hq
            exact hq
          subst hq0
          have hdef : preState (M0.init p0) tr (k + 1) = v := by
            simp only [preState, hk, Option.map_some, Option.getD_some]
          rw [hdef]
          exact (hinvv.2.2.2 0 0).2.1
        · simp only [Shadow.inLab, Shadow.ctlLab, Instr.flow, Shadow.at, (hshadowk 0).2.2.2.2,
            List.filter_nil, List.map_nil, List.append_nil, List.foldl_nil, Nat.or_zero]
      · have hne : ¬ ((0 : Ctx) = c) := fun hh => hc0 hh.symm
        simp only [hne, ↓reduceIte]
        exact hshadowk c
    · by_cases hc0 : c = 0
      · subst hc0
        have hinstr : (M0.code p0).instr ((preState (M0.init p0) tr k).ctl 0).pc =
            some (.jump 3) := by
          rw [hpc1, p0_code_instr]
          simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
            ↓reduceIte, ↓reduceIte]
        simp only [hinstr, ↓reduceIte]
        refine shadowInv_step_p0 (hshadowk 0) (Or.inr (Or.inr rfl)) _ _ _ _ _ _ _ _ _ _ ?_ ?_
        · intro q hq
          simp only [Instr.flow, List.mem_nil_iff] at hq
        · simp only [Shadow.inLab, Shadow.ctlLab, Instr.flow, Shadow.at, (hshadowk 0).2.2.2.2,
            List.filter_nil, List.map_nil, List.append_nil, List.foldl_nil, Nat.or_zero]
      · have hne : ¬ ((0 : Ctx) = c) := fun hh => hc0 hh.symm
        simp only [hne, ↓reduceIte]
        exact hshadowk c
    · exact hshadowk c
    · exact shadowInv_keepDur (hshadowk c) _
    · exact hshadowk c
    · exact hshadowk c
    · exact hshadowk c

end Gabbro.Core.Goal
