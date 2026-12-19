module

public import Core.Trusted.Proofs.K3.A.StepsA
public import Core.Trusted.Proofs.K3.HardwareChoice
public import Core.Trusted.Proofs.Code.ComposeNonVacuous
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Effects, flows, answers, site reach and system keeping over machine A for `p0`
  (assignment K3-A5a): the only effect step is the send of context `0` at address `0`, the one
  site of the text; its shadow label and answer dependencies are empty along every trace, so
  the send flows within channel `0` and no answer is depended on; the site is reached by the
  one-step send trace from the start; and dual sessions over accepted programs of `M0` force
  the empty wiring, under which the system legs are vacuous.
-/

/-- No context of `p0` is a device context. -/
theorem p0_not_device : ∀ c, deviceCtx p0 c = false := by
  intro c
  simp only [deviceCtx, p0_selections.2.2.2.1, List.any_nil]

/-- The site map of `M0` at `p0`: address `4` alone, site `0`. -/
theorem p0_siteOf : ∀ pc, M0.siteOf p0 pc = if pc = 4 then some 0 else none :=
  fun pc => p0_siteOfAddr pc

/-- An acting step at index `k` of a trace of `p0`: the state before it keeps the invariant,
    every shadow before it is untainted, the context is `0`, and the step is the send at
    address `0` or the jump at address `1`. -/
theorem trace_act_at_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {tr : List (Option CEv × CSys)} (htr : Trace (M0.step p0 h) (M0.init p0) tr)
    {k c : Nat} {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (hkact : (tr[k]?).map Prod.fst = some (some (.act c r vv d cell w rd))) :
    P0Inv (preState (M0.init p0) tr k) ∧
      (∀ c', ShadowInv (shadowOf (M0.code p0) (M0.init p0) tr k c')) ∧
      c = 0 ∧
      ((((preState (M0.init p0) tr k).ctl 0).pc = 3 ∧
          r = none ∧ vv = false ∧
          (M0.code p0).instr ((preState (M0.init p0) tr k).ctl 0).pc =
            some (.const 0 0)) ∨
        (((preState (M0.init p0) tr k).ctl 0).pc = 4 ∧
          r = some (.send 0 ⟨0, 0, 0⟩ 0 false none) ∧ vv = true ∧
          (M0.code p0).instr ((preState (M0.init p0) tr k).ctl 0).pc =
            some (.send 0 0 0 0 false none)) ∨
        (((preState (M0.init p0) tr k).ctl 0).pc = 5 ∧
          r = none ∧ vv = false ∧
          (M0.code p0).instr ((preState (M0.init p0) tr k).ctl 0).pc =
            some (.jump 3))) := by
  have hklen : k < tr.length := by
    by_contra hlt
    have hnone : tr[k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [hnone] at hkact
    simp only [Option.map_none] at hkact
    cases hkact
  obtain ⟨hpreInv, hshadow⟩ := trace_preState_shadowInv_p0 hf hc htr k (Nat.le_of_lt hklen)
  obtain ⟨e, v, hk⟩ : ∃ e v, tr[k]? = some (e, v) := by
    cases hget : tr[k]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hget
      omega
    | some p =>
      exact ⟨p.1, p.2, rfl⟩
  obtain ⟨hstepk, -, -⟩ := trace_step_at_p0 hf hc htr p0Inv_init k e v hk
  have he : e = some (.act c r vv d cell w rd) := by
    rw [hk] at hkact
    simp only [Option.map_some] at hkact
    exact Option.some.inj hkact
  obtain ⟨hc0, hform⟩ := act_form_p0 hf hc hpreInv hstepk he
  refine ⟨hpreInv, hshadow, hc0, ?_⟩
  rcases hform with ⟨hpc, hr, hvv⟩ | ⟨hpc, hr, hvv⟩ | ⟨hpc, hr, hvv⟩
  · refine Or.inl ⟨hpc, hr, hvv, ?_⟩
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  · refine Or.inr (Or.inl ⟨hpc, hr, hvv, ?_⟩)
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
  · refine Or.inr (Or.inr ⟨hpc, hr, hvv, ?_⟩)
    rw [hpc, p0_code_instr]
    simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte,
      ↓reduceIte, ↓reduceIte]

/-- Effects over A for `p0` are faithful: the one site of the text is the send at address `0`,
    every address mapped to it is `0`, the send step has exactly the effect its site names,
    and the jump step has no effect and no site. -/
theorem k3_effectsA {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    EffectsFaithful (M0.step p0 h) (M0.init p0) (sitesOf p0) (M0.siteOf p0)
      (deviceCtx p0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [p0_sitesOf] at hs
    simp only [List.length_cons, List.length_nil] at hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨4, by rw [p0_siteOf]; simp only [↓reduceIte]⟩
  · intro pc pc' s h1 h2
    have hpc : pc = 4 := by
      by_contra hne
      rw [p0_siteOf] at h1
      simp only [hne, ↓reduceIte] at h1
      cases h1
    have hpc' : pc' = 4 := by
      by_contra hne
      rw [p0_siteOf] at h2
      simp only [hne, ↓reduceIte] at h2
      cases h2
    rw [hpc, hpc']
  · intro tr htr k c r vv d cell w _rd hkact _
    obtain ⟨hpreInv, -, hc0, hform⟩ := trace_act_at_p0 hf hc htr hkact
    subst hc0
    constructor
    · intro ef hef
      rcases hform with ⟨hpc, hr, -, -⟩ | ⟨hpc, hr, -, -⟩ | ⟨-, hr, -, -⟩
      · subst hr
        simp only [Option.bind_none] at hef
        cases hef
      · subst hr
        simp only [Option.bind_some, Step.effect, Option.some.injEq] at hef
        subst hef
        refine ⟨0, [Effect.send], ?_, ?_, List.mem_singleton.mpr rfl⟩
        · rw [p0_siteOf, hpc]
          simp only [↓reduceIte]
        · rw [p0_sitesOf]
          rfl
      · subst hr
        simp only [Option.bind_none] at hef
        cases hef
    · intro s es hsiteproof hsitesat
      have hs0 : s = 0 := by
        cases s with
        | zero => rfl
        | succ s' =>
          rw [p0_sitesOf] at hsitesat
          simp only [List.getElem?_cons_succ, List.getElem?_nil] at hsitesat
          cases hsitesat
      subst hs0
      have hes : es = [Effect.send] := by
        rw [p0_sitesOf] at hsitesat
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hsitesat
        exact hsitesat.symm
      subst hes
      have hpc : ((preState (M0.init p0) tr k).ctl 0).pc = 4 := by
        by_contra hne
        rw [p0_siteOf] at hsiteproof
        simp only [hne, ↓reduceIte] at hsiteproof
        cases hsiteproof
      rcases hform with ⟨hpcc, -, -, -⟩ | ⟨-, hr, -, -⟩ | ⟨hpcj, -, -, -⟩
      · rw [hpc] at hpcc
        cases hpcc
      · subst hr
        exact ⟨Effect.send, by simp only [Option.bind_some, Step.effect],
          List.mem_singleton.mpr rfl⟩
      · rw [hpc] at hpcj
        cases hpcj

/-- Flows over A for `p0`: the jump step is no flow case, and the send of context `0` carries
    the empty shadow label within channel `0`. -/
theorem k3_flowsA {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    FlowsKept (M0.step p0 h) (M0.code p0) (M0.decl p0).level (M0.init p0) := by
  intro tr htr k c r vv d cell w _rd ins hkact hins
  obtain ⟨hpreInv, hshadow, hc0, hform⟩ := trace_act_at_p0 hf hc htr hkact
  subst hc0
  rcases hform with ⟨hpc, -, -, hins'⟩ | ⟨hpc, -, -, hins'⟩ | ⟨hpc, -, -, hins'⟩
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    exact True.intro
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hat := shadowInv_at (hshadow 0) ((preState (M0.init p0) tr k).ctl 0).pc
    have hlab0 : ((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).lab 0 = 0 := hat.1 0
    have hctlLab0 : ((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).ctlLab = 0 := by
      simp only [Shadow.ctlLab, hat.2.2.2.2, List.foldl_nil]
    have hrel : ((preState (M0.init p0) tr k).ctl 0).rel 0 = false :=
      (hpreInv.2.2.2 0 0).2.2.1
    show Flows (((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).sendLab 0 0 0 false
        (((preState (M0.init p0) tr k).ctl 0).rel 0)) 0
    have hsend0 : ((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).sendLab 0 0 0 false
        (((preState (M0.init p0) tr k).ctl 0).rel 0) = 0 := by
      simp only [Shadow.sendLab, hlab0, hctlLab0, hrel, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ite_false, Nat.zero_or, Nat.or_zero]
    rw [hsend0]
    simp only [Flows, Nat.zero_and]
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    exact True.intro

/-- Answers over A for `p0` are current: neither the send nor the jump depends on any answer,
    since every shadow register and control answer list along a trace is empty. -/
theorem k3_answersA {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    AnswersCurrent (M0.step p0 h) (M0.code p0) (M0.init p0) := by
  intro tr htr k c r vv d cell w _rd ins hkact hins m hm
  obtain ⟨hpreInv, hshadow, hc0, hform⟩ := trace_act_at_p0 hf hc htr hkact
  subst hc0
  have hat := shadowInv_at (hshadow 0) ((preState (M0.init p0) tr k).ctl 0).pc
  rcases hform with ⟨hpc, -, -, hins'⟩ | ⟨hpc, -, -, hins'⟩ | ⟨hpc, -, -, hins'⟩
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hdeps : ((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).deps (.const 0 0)
        (fun r => (((preState (M0.init p0) tr k).ctl 0).msg r).toList) = [] := by
      simp only [Shadow.deps, Instr.effect, Bool.false_eq_true, ↓reduceIte, ite_false]
    rw [hdeps] at hm
    cases hm
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hdeps : ((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).deps (.send 0 0 0 0 false none)
        (fun r => (((preState (M0.init p0) tr k).ctl 0).msg r).toList) = [] := by
      simp only [Shadow.deps, Instr.effect, ↓reduceIte, Shadow.inAns, Shadow.ctlAns, hat.2.2.2.2,
        hat.2.2.1, hat.2.2.2.1, Instr.flow, Option.toList_none, List.append_nil, List.flatMap_nil,
        List.flatMap_cons, List.nil_append]
    rw [hdeps] at hm
    cases hm
  · rw [hins'] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hdeps : ((shadowOf (M0.code p0) (M0.init p0) tr k 0).at
        ((preState (M0.init p0) tr k).ctl 0).pc).deps (.jump 3)
        (fun r => (((preState (M0.init p0) tr k).ctl 0).msg r).toList) = [] := by
      simp only [Shadow.deps, Instr.effect, Bool.false_eq_true, ↓reduceIte, ite_false]
    rw [hdeps] at hm
    cases hm

/-- The one site of `p0` over A is reached: the send step from the start state, under a
    hardware choice satisfying the selected rows. -/
theorem k3_siteReached : ∀ s, s < (sitesOf p0).length →
    ∃ h, M0.rowsHold p0 h ∧
      SiteReached (M0.step p0 h) (M0.init p0) (M0.siteOf p0) (deviceCtx p0) s := by
  intro s hs
  have hlen : (sitesOf p0).length = 1 := by
    rw [p0_sitesOf]
    rfl
  have hs0 : s = 0 := by omega
  subst hs0
  obtain ⟨h, hrows⟩ := p0_rowsHold_witness
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  have hpcinit : ((M0.init p0).ctl 0).pc = 3 := by
    show (Ctl.init (M0.code p0) 0).pc = 3
    simp only [Ctl.init, p0_code_entry]
  obtain ⟨d1, cell1, w1, v1, hstep1, -, hpc1⟩ := const_step_p0 hf hc p0Inv_init hpcinit
  obtain ⟨d, cell, w, v, hstep, -, -⟩ := send_step_p0 hf hc
    (cstep_p0_class hf hc p0Inv_init hstep1).1 hpc1
  refine ⟨h, hrows,
    [(some (.act 0 none false d1 cell1 w1 false), v1),
      (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false), v)],
    1, 0, some (.send 0 ⟨0, 0, 0⟩ 0 false none), true, d, cell, w, false,
    Trace.cons hstep1 (Trace.cons hstep (Trace.nil v)), rfl, p0_not_device 0, ?_⟩
  show M0.siteOf p0 (v1.ctl 0).pc = some 0
  rw [p0_siteOf, hpc1]
  simp only [↓reduceIte]

/-- System keeping over A for `M0`: dual sessions over programs `M0` accepts force the empty
    wiring, since every accepted program is `p0`, whose every session declaration is `none`;
    under the empty wiring every clause of `SystemKept` is vacuous. -/
theorem k3_systemKept : ∀ (ps : List String) (hs : Nat → Hw) w,
    (∀ p ∈ ps, M0.accepts p) →
    (∀ k, k < ps.length → M0.rowsHold (ps.getD k "") (hs k)) →
    DualSessions (fun k => M0.decl (ps.getD k "")) ps.length w →
    SystemKept (fun k => M0.code (ps.getD k "")) (fun k => M0.decl (ps.getD k ""))
      hs ps.length w (fun k => M0.init (ps.getD k "")) := by
  intro ps hs w hacc _ hdual
  have hw0 : w = [] := by
    by_contra hne
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil w hne
    obtain ⟨halt, -, -, -, -, ts, hsession, -⟩ := hdual.1 l hl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsess, _⟩ := p0_decl
    have hmem : ps.getD l.a "" ∈ ps := by
      rw [List.getD_eq_getElem (l := ps) (d := "") halt]
      exact List.getElem_mem halt
    have hpa : ps.getD l.a "" = p0 := (m0_accepts_iff _).mp (hacc _ hmem)
    change (M0.decl (ps.getD l.a "")).session l.ch₁ = some (l.q₁, false, ts) at hsession
    rw [hpa] at hsession
    have hnone : (M0.decl p0).session l.ch₁ = none := hsess l.ch₁
    rw [hnone] at hsession
    cases hsession
  rw [hw0]
  exact systemKept_unlinked _ _ _ _ _

end Gabbro.Core.Goal
