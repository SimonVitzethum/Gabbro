module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.Facts
public import Core.Trusted.Proofs.K3.A.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Shared step constructions for the machine-A legs of the F1 family (assignment K3-W1a):
  the code facts as one bundle, the send and jump steps from an invariant state, the form
  of an acting step, preservation of the address over non-acting steps, and the trace
  invariants (state and shadow) along a trace.  Adapted from `Proofs/K3/A/StepsA.lean`.
-/

/-- The code facts of an F1 program: its instruction formula, its entry, and that no
    context is an outside party. -/
structure F1Facts (code : Code) (decl : Decl) (K Ls Ch : Nat) : Prop where
  formula : ∀ pc, code.instr pc =
    if pc = K then some (.send 0 0 Ls Ch false none)
    else if pc = K + 1 then some (.jump K) else none
  entry : ∀ c, code.entry c = K
  outside : ∀ c, decl.outside c = false

/-- Every instruction of an F1 program is the send or the jump. -/
theorem F1Facts.cases {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch) :
    ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K) :=
  f1_instr_cases_of_formula hF.formula

/-- The code facts of a program under a model with the trusted elaboration. -/
theorem f1Facts_mk {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hE : ∀ q, M.elaborate q = elaborateText q) (hdev : devicesOfText p = [])
    (hformula : ∀ pc, (elaborateText p).instr pc =
      if pc = K then some (.send 0 0 Ls Ch false none)
      else if pc = K + 1 then some (.jump K) else none)
    (hentry : ∀ c, (elaborateText p).entry c = K)
    (hout : ∀ c, (M.decl p).outside c = false) :
    F1Facts (M.code p) (M.decl p) K Ls Ch :=
  ⟨fun pc => by rw [f1_code_eq_elaborate hE hdev]; exact hformula pc,
   fun c => by rw [f1_code_eq_elaborate hE hdev]; exact hentry c, hout⟩

/-- An invariant state is not final. -/
theorem f1_not_codeFinal {decl : Decl} {K : Nat} (hout : ∀ c, decl.outside c = false)
    {u : CSys} (hu : F1Inv decl K u) : ¬ CodeFinal decl u := by
  intro hfin
  have hstarted : u.ref.started 0 = true := (hu.1.1 0).trans rfl
  have hended := hfin 0 hstarted (hout 0)
  rw [hu.1.2.1 0] at hended
  cases hended

/-- The send step of context `0` from an invariant state at the head. -/
theorem f1_send_step {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) (hpc : (u.ctl 0).pc = K) :
    ∃ d cell w v, CStep code decl h u
        (some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ Ch false none)) true d cell w false)) v ∧
      F1Inv decl K v ∧ (v.ctl 0).pc = K + 1 := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have haj := ctl_atJoin_fields hctl0 code
  have hregA : ((u.ctl 0).atJoin code).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
  have hlabA : ((u.ctl 0).atJoin code).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
  have hctlLabA : ((u.ctl 0).atJoin code).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hinstr : code.instr (u.ctl 0).pc = some (.send 0 0 Ls Ch false none) := by
    rw [hpc, hF.formula]
    simp only [↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin code)
      (h.dur (.send 0 0 Ls Ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.send 0 0 Ls Ch false none))) u.wallTimeline
      (.send 0 0 Ls Ch false none)
      (some (.send 0 ⟨((u.ctl 0).atJoin code).reg 0,
        joinLabel (joinLabel (joinLabel Ls (((u.ctl 0).atJoin code).lab 0))
          (if false && ((u.ctl 0).atJoin code).rel 0 then 0
            else ((u.ctl 0).atJoin code).lab 0))
          (((u.ctl 0).atJoin code).ctlLab),
        ((u.ctl 0).atJoin code).reg 0⟩ Ch
        (false && ((u.ctl 0).atJoin code).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin code) none)))
      (((u.ctl 0).atJoin code).next) :=
    Exec.send 0 0 Ls Ch false none
  have hstep0 := CStep.act (f1_not_codeFinal hF.outside ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (hF.outside 0) (f1_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hr : (some (.send 0 ⟨((u.ctl 0).atJoin code).reg 0,
        joinLabel (joinLabel (joinLabel Ls (((u.ctl 0).atJoin code).lab 0))
          (if false && ((u.ctl 0).atJoin code).rel 0 then 0
            else ((u.ctl 0).atJoin code).lab 0))
          (((u.ctl 0).atJoin code).ctlLab),
        ((u.ctl 0).atJoin code).reg 0⟩ Ch
        (false && ((u.ctl 0).atJoin code).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin code) none)) : Option Step) =
      some (.send 0 ⟨0, Ls, 0⟩ Ch false none) := by
    simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
      joinLabel_zero_right, authMsg, Option.some.injEq, reduceCtorEq]
  have hvis : visibleTo u.ref (some (.send 0 ⟨((u.ctl 0).atJoin code).reg 0,
        joinLabel (joinLabel (joinLabel Ls (((u.ctl 0).atJoin code).lab 0))
          (if false && ((u.ctl 0).atJoin code).rel 0 then 0
            else ((u.ctl 0).atJoin code).lab 0))
          (((u.ctl 0).atJoin code).ctlLab),
        ((u.ctl 0).atJoin code).reg 0⟩ Ch
        (false && ((u.ctl 0).atJoin code).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin code) none))) = true := by
    simp only [hr, visibleTo]
  rw [hvis, hr] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_f1_class hF.cases hF.entry hF.outside hc ⟨href, hpcInv, hpcOther, hctlInv⟩
      hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]
  show ((u.ctl 0).atJoin code).pc + 1 = K + 1
  rw [haj.1, hpc]

/-- The jump step of context `0` from an invariant state just past the head. -/
theorem f1_jump_step {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) (hpc : (u.ctl 0).pc = K + 1) :
    ∃ d cell w v, CStep code decl h u
        (some (.act 0 none false d cell w false)) v ∧
      F1Inv decl K v ∧ (v.ctl 0).pc = K := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
  have hinstr : code.instr (u.ctl 0).pc = some (.jump K) := by
    rw [hpc, hF.formula]
    simp only [show ¬ ((K + 1 : Nat) = K) by omega, ↓reduceIte, ↓reduceIte]
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin code)
      (h.dur (.jump K) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump K))) u.wallTimeline
      (.jump K) none { ((u.ctl 0).atJoin code) with pc := K } :=
    Exec.jump K
  have hstep0 := CStep.act (f1_not_codeFinal hF.outside ⟨href, hpcInv, hpcOther, hctlInv⟩)
    (hF.outside 0) (f1_started_zero ⟨href, hpcInv, hpcOther, hctlInv⟩) (href.2.1 0)
    hinstr hexec
  have hvis : visibleTo u.ref (none : Option Step) = false := rfl
  rw [hvis] at hstep0
  refine ⟨_, _, _, _, hstep0,
    (cstep_f1_class hF.cases hF.entry hF.outside hc ⟨href, hpcInv, hpcOther, hctlInv⟩
      hstep0).1, ?_⟩
  simp only [upd, ↓reduceIte]

/-- From an invariant state context `0` can always act. -/
theorem f1_enabled_zero {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) : Enabled code decl h u 0 := by
  obtain (hpc | hpc) := hu.2.1
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := f1_send_step hF hc hu hpc
    exact ⟨some (.send 0 ⟨0, Ls, 0⟩ Ch false none), true, d, cell, w, false, v, hstep⟩
  · obtain ⟨d, cell, w, v, hstep, -, -⟩ := f1_jump_step hF hc hu hpc
    exact ⟨none, false, d, cell, w, false, v, hstep⟩

/-- An acting step from an invariant state at F1 is the send at the head (visible) or the
    jump just past it (control only). -/
theorem f1_act_form {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) {e : Option CEv} {v : CSys}
    (hs : CStep code decl h u e v)
    {c : Ctx} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (he : e = some (.act c r vv d cell w rd)) :
    c = 0 ∧ (((u.ctl 0).pc = K ∧ r = some (.send 0 ⟨0, Ls, 0⟩ Ch false none) ∧ vv = true) ∨
      ((u.ctl 0).pc = K + 1 ∧ r = none ∧ vv = false)) := by
  obtain ⟨-, hev, -⟩ := cstep_f1_class hF.cases hF.entry hF.outside hc hu hs
  rw [he] at hev
  rcases hev with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inl ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨_, _, _, h1, hpc⟩ := hcase
    simp only [Option.some.injEq, CEv.act.injEq] at h1
    obtain ⟨hc0, hr, hvv, -, -, -, -⟩ := h1
    exact ⟨hc0, Or.inr ⟨hpc, hr, hvv⟩⟩
  · obtain ⟨_, h1, -, -⟩ := hcase
    cases h1
  · cases hcase
  · obtain ⟨_, h1⟩ := hcase
    cases h1
  · obtain ⟨_, _, h1, -, -⟩ := hcase
    cases h1
  · obtain ⟨_, _, _, _, _, _, h1, -⟩ := hcase
    cases h1
  · obtain ⟨_, _, h1⟩ := hcase
    cases h1

/-- The jump back: an acting step of context `0` just past the head lands at the head. -/
theorem f1_act_jump_pc {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} (hu : F1Inv decl K u) {d cell w : Nat} {rd : Bool}
    (hs : CStep code decl h u (some (.act 0 none false d cell w rd)) v)
    : (v.ctl 0).pc = K := by
  obtain ⟨-, hform⟩ := f1_act_form hF hc hu hs rfl
  rcases hform with ⟨-, hr, -⟩ | ⟨-, -, -⟩
  · cases hr
  · cases hs with
    | act hfin hout hstarted hended hinstr hexec =>
      obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := hF.cases _ _ hinstr
      · cases hexec
      · cases hexec
        simp only [upd, ↓reduceIte]

/-- A step that is no acting step of context `0` and no crash keeps the address of
    context `0`. -/
theorem f1_pc_preserved {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} (hu : F1Inv decl K u) {e : Option CEv}
    (hs : CStep code decl h u e v)
    (hnoact : ∀ r vv d cell w rd, e ≠ some (.act 0 r vv d cell w rd))
    (hnocrash : e ≠ some (.env .crash)) :
    (v.ctl 0).pc = (u.ctl 0).pc := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hs with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    exact (hnoact _ _ _ _ _ _ rfl).elim
  | env hout =>
    rename_i r
    rcases outsideStep_f1_class hF.outside href hout with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, v, rfl, hv⟩)
    · show (afterOutside code (.recv c m) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · exact (hnocrash rfl).elim
    · show (afterOutside code (.writeBack l) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
    · show (afterOutside code (.fault l v) u.ctl 0).pc = (u.ctl 0).pc
      simp only [afterOutside]
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    rfl
  | noise htouches =>
    rfl
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- The step at index `k` of a trace at F1 starts in the state before it, and the
    invariant holds before it and after it. -/
theorem f1_trace_step_at {code : Code} {decl : Decl} {K Ls Ch : Nat} (hF : F1Facts code decl K Ls Ch)
    {h : Hw} (hc : h.cpuFaults = false) :
    ∀ {u0 : CSys} {tr : List (Option CEv × CSys)},
      Trace (CStep code decl h) u0 tr → F1Inv decl K u0 → ∀ k e v, tr[k]? = some (e, v) →
        CStep code decl h (preState u0 tr k) e v ∧ F1Inv decl K (preState u0 tr k) ∧
          F1Inv decl K v := by
  intro u0 tr htr
  induction htr with
  | nil s =>
    intro _ k e v hk
    simp only [List.getElem?_nil] at hk
    cases hk
  | cons hstep _ ih =>
    rename_i s0 v0 e0 tr' htr'
    intro hu k e v hk
    have hv0 : F1Inv decl K v0 :=
      (cstep_f1_class hF.cases hF.entry hF.outside hc hu hstep).1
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

/-- A send or a jump step of the shadow: an untainted shadow stays untainted. -/
theorem f1_shadowInv_step {sh : Shadow Msg} {K Ls Ch : Nat} (h : ShadowInv sh) {pc : Nat}
    {ins : Instr} (hins : ins = .send 0 0 Ls Ch false none ∨ ins = .jump K)
    (join : Option Nat) (post : Reg → Nat) (postCap : Reg → Nat) (msgAns : Reg → List Msg)
    (took : Option (Nat × Option Msg)) (words : List Nat) (tookLab freeLab : Nat) (ph : Msg) (phQ : Nat) :
    ShadowInv (sh.step pc ins join post postCap msgAns took words tookLab freeLab ph phQ) := by
  obtain ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ := h
  have hat := shadowInv_at ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ pc
  rcases hins with rfl | rfl <;>
    simp only [Shadow.step, Shadow.at, hctl, List.filter_nil, Instr.flow, List.mem_nil_iff,
      Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, rfl⟩

/-- Along a trace at F1, the invariant holds before every step and the shadow of every
    context stays untainted. -/
theorem f1_trace_preState_shadowInv {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u0 : CSys} (hu0 : F1Inv decl K u0)
    {tr : List (Option CEv × CSys)} (htr : Trace (CStep code decl h) u0 tr) :
    ∀ k, k ≤ tr.length →
      F1Inv decl K (preState u0 tr k) ∧
        ∀ c, ShadowInv (shadowOf code u0 tr k c) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hu0, fun _ => shadowInv_empty⟩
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
    obtain ⟨hstepk, -, hinvv⟩ := f1_trace_step_at hF hc htr hu0 k e v hk
    have hpre : F1Inv decl K (preState u0 tr (k + 1)) := by
      have hdef : preState u0 tr (k + 1) = v := by
        simp only [preState, hk, Option.map_some, Option.getD_some]
      rw [hdef]
      exact hinvv
    refine ⟨hpre, fun c => ?_⟩
    obtain ⟨-, hform, -⟩ := cstep_f1_class hF.cases hF.entry hF.outside hc hinvk hstepk
    simp only [shadowOf, hk, Option.map_some]
    rcases hform with ⟨d, cell, w, rfl, hpc0⟩ | ⟨d, cell, w, rfl, hpc1⟩ |
      ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
      ⟨cell, w, rfl⟩
    · by_cases hc0 : c = 0
      · subst hc0
        have hinstr : code.instr ((preState u0 tr k).ctl 0).pc =
            some (.send 0 0 Ls Ch false none) := by
          rw [hpc0, hF.formula]
          simp only [↓reduceIte]
        simp only [hinstr, ↓reduceIte]
        exact f1_shadowInv_step (K := K) (Ls := Ls) (Ch := Ch) (hshadowk 0) (Or.inl rfl) _ _ _ _ _ _ _ _ _ _
      · have hne : ¬ ((0 : Ctx) = c) := fun hh => hc0 hh.symm
        have hinstr : code.instr ((preState u0 tr k).ctl 0).pc =
            some (.send 0 0 Ls Ch false none) := by
          rw [hpc0, hF.formula]
          simp only [↓reduceIte]
        simp only [hne, hinstr, ↓reduceIte]
        exact hshadowk c
    · by_cases hc0 : c = 0
      · subst hc0
        have hinstr : code.instr ((preState u0 tr k).ctl 0).pc =
            some (.jump K) := by
          rw [hpc1, hF.formula]
          simp only [show ¬ ((K + 1 : Nat) = K) by omega, ↓reduceIte, ↓reduceIte]
        simp only [hinstr, ↓reduceIte]
        exact f1_shadowInv_step (K := K) (Ls := Ls) (Ch := Ch) (ins := .jump K) (hshadowk 0) (Or.inr rfl) _ _ _ _ _ _ _ _ _ _
      · have hne : ¬ ((0 : Ctx) = c) := fun hh => hc0 hh.symm
        have hinstr : code.instr ((preState u0 tr k).ctl 0).pc =
            some (.jump K) := by
          rw [hpc1, hF.formula]
          simp only [show ¬ ((K + 1 : Nat) = K) by omega, ↓reduceIte, ↓reduceIte]
        simp only [hne, hinstr, ↓reduceIte]
        exact hshadowk c
    · exact hshadowk c
    · exact shadowInv_keepDur (hshadowk c) _
    · exact hshadowk c
    · exact hshadowk c
    · exact hshadowk c
    · exact hshadowk c


/-!
  The course pattern of the F1 family over A (determinism, K3-W1a): the forced
  send/tick course from the head, receipts at input-view positions.
-/
/-- The one send event of the family, untimed. -/
def f1S : Ev := .send 0 ⟨0, 0, 0⟩ 0 false none

/-- The one tick event of the family, untimed. -/
def f1T : Ev := .tick 0 0 false

/-- The input part of a course event: a receipt shows itself, every other event is blank. -/
def f1Inp : Ev → Option Ev
  | .recv c m => some (.recv c m)
  | _ => none

/-- A course event is not a receipt. -/
def f1NotRecv : Ev → Bool
  | .recv _ _ => false
  | _ => true

/-- The forced non-receipt event at a pattern phase (`0`: send, else tick). -/
def f1PatEv (phase : Nat) : Ev := if phase = 0 then f1S else f1T

/-- The next pattern phase after a forced event. -/
def f1PatNext (phase : Nat) : Nat := if phase = 0 then 1 else if phase = 1 then 2 else 0

/-- The course read off an input view at a pattern phase. -/
def f1CourseOfView : Nat → List (Option Ev) → List Ev
  | _, [] => []
  | phase, some e :: vs => e :: f1CourseOfView phase vs
  | phase, none :: vs => f1PatEv phase :: f1CourseOfView (f1PatNext phase) vs

/-- The pattern phase after an input view. -/
def f1PhaseAfter : Nat → List (Option Ev) → Nat
  | phase, [] => phase
  | phase, some _ :: vs => f1PhaseAfter phase vs
  | phase, none :: vs => f1PhaseAfter (f1PatNext phase) vs

/-- A list of forced events follows the pattern from a phase. -/
def f1PatPref : Nat → List Ev → Prop
  | _, [] => True
  | 0, e :: l => e = f1S ∧ f1PatPref 1 l
  | 1, e :: l => e = f1T ∧ f1PatPref 2 l
  | _ + 2, e :: l => e = f1T ∧ f1PatPref 0 l

/-- Reading a course off a view appends. -/
theorem f1CourseOfView_append (phase : Nat) (vs vs' : List (Option Ev)) :
    f1CourseOfView phase (vs ++ vs') =
      f1CourseOfView phase vs ++ f1CourseOfView (f1PhaseAfter phase vs) vs' := by
  induction vs generalizing phase with
  | nil => rfl
  | cons a vs ih =>
    cases a with
    | none =>
      simp only [List.cons_append, f1CourseOfView, f1PhaseAfter, ih]
    | some e =>
      simp only [List.cons_append, f1CourseOfView, f1PhaseAfter, ih]

/-- Prefix-related input views give prefix-related courses. -/
theorem f1CourseOfView_prefix (phase : Nat) {vs vs' : List (Option Ev)}
    (h : vs <+: vs') : f1CourseOfView phase vs <+: f1CourseOfView phase vs' := by
  obtain ⟨t, rfl⟩ := h
  rw [f1CourseOfView_append]
  exact ⟨f1CourseOfView (f1PhaseAfter phase vs) t, rfl⟩

/-- A course following the pattern is the course read off its input view. -/
theorem f1_course_eq {phase : Nat} {vs : List (Option Ev)} {es : List Ev}
    (hpat : f1PatPref phase (es.filter f1NotRecv))
    (hform : ∀ e ∈ es, e = f1S ∨ e = f1T ∨ ∃ c m, e = .recv c m)
    (hinp : es.map f1Inp = vs) : es = f1CourseOfView phase vs := by
  induction es generalizing phase vs with
  | nil =>
    simp only [List.map_nil] at hinp
    subst hinp
    rfl
  | cons a es ih =>
    have htail : ∀ e ∈ es, e = f1S ∨ e = f1T ∨ ∃ c m, e = .recv c m :=
      fun e he => hform e (List.mem_cons_of_mem _ he)
    obtain (rfl | rfl | ⟨c, m, rfl⟩) := hform a List.mem_cons_self
    · have hfil : (f1S :: es).filter f1NotRecv = f1S :: es.filter f1NotRecv := rfl
      rw [hfil] at hpat
      cases phase with
      | zero =>
        simp only [f1PatPref] at hpat
        cases vs with
        | nil => simp only [List.map_cons] at hinp; cases hinp
        | cons b vs' =>
          simp only [List.map_cons, List.cons.injEq] at hinp
          obtain ⟨hb, hinp'⟩ := hinp
          have hb' : b = none := hb.symm
          subst hb'
          simp only [f1CourseOfView, f1PatEv, f1PatNext, ↓reduceIte]
          rw [ih hpat.2 htail hinp']
      | succ p1 =>
        cases p1 with
        | zero =>
          simp only [f1PatPref] at hpat
          obtain ⟨hcontra, -⟩ := hpat
          cases hcontra
        | succ p2 =>
          simp only [f1PatPref] at hpat
          obtain ⟨hcontra, -⟩ := hpat
          cases hcontra
    · have hfil : (f1T :: es).filter f1NotRecv = f1T :: es.filter f1NotRecv := rfl
      rw [hfil] at hpat
      cases phase with
      | zero =>
        simp only [f1PatPref] at hpat
        obtain ⟨hcontra, -⟩ := hpat
        cases hcontra
      | succ p1 =>
        cases p1 with
        | zero =>
          simp only [f1PatPref] at hpat
          cases vs with
          | nil => simp only [List.map_cons] at hinp; cases hinp
          | cons b vs' =>
            simp only [List.map_cons, List.cons.injEq] at hinp
            obtain ⟨hb, hinp'⟩ := hinp
            have hb' : b = none := hb.symm
            subst hb'
            simp only [f1CourseOfView, f1PatEv, f1PatNext, ↓reduceIte,
              show ¬ ((1 : Nat) = 0) by omega, ite_false]
            rw [ih hpat.2 htail hinp']
        | succ p2 =>
          simp only [f1PatPref] at hpat
          cases vs with
          | nil => simp only [List.map_cons] at hinp; cases hinp
          | cons b vs' =>
            simp only [List.map_cons, List.cons.injEq] at hinp
            obtain ⟨hb, hinp'⟩ := hinp
            have hb' : b = none := hb.symm
            subst hb'
            simp only [f1CourseOfView, f1PatEv, f1PatNext, ↓reduceIte,
              show ¬ (p2 + 2 = 0) by omega, show ¬ (p2 + 2 = 1) by omega, ite_false]
            rw [ih hpat.2 htail hinp']
    · have hfil : ((Ev.recv c m) :: es).filter f1NotRecv = es.filter f1NotRecv := rfl
      rw [hfil] at hpat
      cases vs with
      | nil => simp only [List.map_cons] at hinp; cases hinp
      | cons b vs' =>
        simp only [List.map_cons, List.cons.injEq] at hinp
        obtain ⟨hb, hinp'⟩ := hinp
        have hb' : b = some (.recv c m) := hb.symm
        subst hb'
        simp only [f1CourseOfView]
        rw [ih hpat htail hinp']

end Gabbro.Core.Goal.M1.FamA
