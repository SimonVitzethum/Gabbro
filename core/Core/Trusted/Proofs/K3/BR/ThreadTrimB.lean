module

public import Core.Trusted.Proofs.K3.BR.PhaseAfterB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Trimming a thread derivation at `p0` to a prefix (assignment K3-PB): from a control in a phase,
  the derivation splits at index `n` into the events before `n`, after which the control stands in
  the phase the list fold reaches, and the derivation of the remaining events; the event standing
  exactly at `n` (if any) has the head form of that phase. The send is the only emitting
  instruction and the jump the only silent one; a stop never stands at `0` or `1`, and faults are
  switched off. A tick of the send or the jump does not read.
-/

/-- Trimming a thread derivation at `n`: the control reaches the phase the dropped events fold to,
    the remaining events derive from there, and the event at `n`, if any, has the head form of the
    phase reached. -/
theorem thread_trim_head {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)},
      Thread x (M0.code p0) hw 0 t evs → ∀ (φ : BPhaseL), BPhaseOf t φ →
      evs.Pairwise (fun a b => a.1 < b.1) → ∀ n : Nat,
      ∃ φ' t', BPhaseOf t' φ' ∧ (φ' = phaseAfter φ (evs.filter (fun p => decide (p.1 < n))) ∨
        (phaseAfter φ (evs.filter (fun p => decide (p.1 < n))) = .p0 ∧ φ' = .pc1)) ∧
        Thread x (M0.code p0) hw 0 t' (evs.filter (fun p => decide (n ≤ p.1))) ∧
        ∀ i e, (i, e) ∈ evs → i = n → NextForm φ' e := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro φ ht _ n
    exact ⟨φ, t, ht, Or.inl rfl, Thread.done t, fun i e hmem _ => absurd hmem List.not_mem_nil⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro φ ht hsorted n
    have hcore : BCore t := bPhaseOf_core ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl⟩ := hcore
    cases φ with
    | p0 =>
      have ht0 : BPhaseOf t .p0 := ht
      have hat := bInv_atJoin (bPhaseOf_bInv ht) (M0.code p0).joinAt
      obtain ⟨hregA, hlabA, hrelA, -, -, -, -, hctlA, -⟩ := hat
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨hpc3, rins⟩ | ⟨-, rins⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | const r v =>
          have hqe : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                  ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  hw.timingCell dm, w, false⟩ } : TCtl).owed =
                some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                  ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  hw.timingCell dm, w, false⟩ := rfl
          by_cases hn : n ≤ nextIndex x evs
          · refine ⟨.p0, t, ht0, ?_, ?_, ?_⟩
            · have hnil : evs.filter (fun p => decide (p.1 < n)) = [] :=
                filter_eq_nil_of_all (fun p hp => by
                  have hle : nextIndex x evs ≤ p.1 := by
                    cases evs with
                    | nil => cases hp
                    | cons q evs' =>
                      rcases List.mem_cons.mp hp with hpair | htail
                      · cases hpair
                        exact le_refl _
                      · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 (p) htail)
                  show decide (p.1 < n) = false
                  rw [decide_eq_false_iff_not]
                  omega)
              rw [hnil]
              exact Or.inl rfl
            · have hself : evs.filter (fun p => decide (n ≤ p.1)) = evs :=
                filter_eq_self_of_all (fun p hp => by
                  have hle : nextIndex x evs ≤ p.1 := by
                    cases evs with
                    | nil => cases hp
                    | cons q evs' =>
                      rcases List.mem_cons.mp hp with hpair | htail
                      · cases hpair
                        exact le_refl _
                      · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 (p) htail)
                  show decide (n ≤ p.1) = true
                  exact decide_eq_true (by omega))
              rw [hself]
              exact Thread.silent dm w hown hins (Silent.const 0 0) hdm hsub
            · intro i e hmem hin
              have hle : nextIndex x evs ≤ i := by
                cases evs with
                | nil => cases hmem
                | cons q evs' =>
                  rcases List.mem_cons.mp hmem with hpair | htail
                  · cases hpair
                    exact le_refl _
                  · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 (i, e) htail)
              have hi : i = nextIndex x evs := by omega
              cases hsub with
              | tick hown' htk' hu' hsub' =>
                rename_i uu pp ii evv
                have hp : pp = ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                  ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  hw.timingCell dm, w, false⟩ := (Option.some.inj hown').symm
                subst hp
                have hni : ii = nextIndex x ((ii, Ev.tick 0 (hw.dur (.const 0 0) w
                  (t.view (.const 0 0))) false) :: evv) := by simp only [nextIndex]
                have hii : ii = i := hni.trans hi.symm
                rcases List.mem_cons.mp hmem with hpair | htail
                · cases hpair
                  exact Or.inl ⟨_, rfl⟩
                · have hhead := (List.pairwise_cons.mp hsorted).1 (i, e) htail
                  exfalso
                  omega
              | touch hown' htk' hsub' =>
                rename_i uu pp ii evv
                have hp : pp = ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                  ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  hw.timingCell dm, w, false⟩ := (Option.some.inj hown').symm
                subst hp
                change (false : Bool) = true at htk'
                cases htk'
              | emit dm' w' hown' hins' hem' hdm' hsub' =>
                exact absurd hown' (Option.some_ne_none _)
              | silent dm' w' hown' hins' hs' hdm' hsub' =>
                exact absurd hown' (Option.some_ne_none _)
              | spec dm' hown' hdom' hpcEq' hn' htr' hsub' =>
                exact absurd hown' (Option.some_ne_none _)
              | answer hsub' =>
                rename_i ii mm evv
                have hni : ii = nextIndex x ((ii, Ev.recv 0 mm) :: evv) := by simp only [nextIndex]
                have hii : ii = i := hni.trans hi.symm
                rcases List.mem_cons.mp hmem with hpair | htail
                · cases hpair
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
                · have hhead := (List.pairwise_cons.mp hsorted).1 (i, e) htail
                  exfalso
                  omega
              | crash hsub' =>
                rename_i ii evv
                have hni : ii = nextIndex x ((ii, Ev.crash) :: evv) := by simp only [nextIndex]
                have hii : ii = i := hni.trans hi.symm
                rcases List.mem_cons.mp hmem with hpair | htail
                · cases hpair
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                · have hhead := (List.pairwise_cons.mp hsorted).1 (i, e) htail
                  exfalso
                  omega
              | glitch hg hown' hsub' =>
                rw [hc] at hg
                cases hg
              | stop dm' hown' hins' hdom' htail' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                simp only [p0_code_instr, hpc4, show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
              | stopCrash dm' hown' hins' hdom' htail' hsub' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                simp only [p0_code_instr, hpc4, show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
              | done => cases hmem
          · have ht1 : BPhaseOf
                { ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                  owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                    ((t.atJoin (M0.code p0).joinAt).put 0 0
                      (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                    hw.timingCell dm, w, false⟩ } .pc1 :=
              ⟨⟨fun r => by
                show (if r = 0 then 0 % 2 ^ 64 else (t.atJoin (M0.code p0).joinAt).reg r) = 0
                by_cases hr : r = 0
                · subst hr
                  simp only [↓reduceIte, Nat.zero_mod]
                · rw [if_neg hr]
                  exact hregA r,
              fun r => by
                show (if r = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab
                  else (t.atJoin (M0.code p0).joinAt).lab r) = 0
                by_cases hr : r = 0
                · subst hr
                  simp only [↓reduceIte, TCtl.ctlLab, hctl', List.foldl_nil]
                · rw [if_neg hr]
                  exact hlabA r,
              fun r => by
                show (if r = 0 then false else (t.atJoin (M0.code p0).joinAt).rel r) = false
                by_cases hr : r = 0
                · subst hr
                  simp only [↓reduceIte]
                · rw [if_neg hr]
                  exact hrelA r,
              hcap, hcapLab, hmsg, hmsgLab, hctl'⟩,
              ⟨_, rfl, rfl, rfl, by show t.pc + 1 = 4; rw [hpc3]⟩⟩
            obtain ⟨φ', t', hb, hph, hth', hnext⟩ := ih .pc1 ht1 hsorted n
            refine ⟨φ', t', hb, ?_, hth', hnext⟩
            rcases phaseAfter_p0_pc1 ht1 hsub hsorted with hEq | ⟨h0, h1⟩
            · rcases hph with h | ⟨h, hh⟩
              · exact Or.inl (h.trans hEq.symm)
              · exact Or.inr ⟨hEq.trans h, hh⟩
            · rcases hph with h | ⟨h, hh⟩
              · exact Or.inr ⟨h0, h.trans h1⟩
              · exact Or.inr ⟨h0, hh⟩
      · rw [rins] at hs
        cases hs
      · rw [hpc0] at hpc
        cases hpc
    | pc1 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | pc2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | ps0 =>
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨hpc, -⟩ | ⟨-, rins⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
      · rw [hpc0] at hpc
        cases hpc
      · rw [rins] at hs
        cases hs
      · rw [hpc0] at hpc
        cases hpc
    | ps1 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | ps2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | pj1 =>
      rcases ht.2 with ⟨-, hpc1⟩ | ⟨q, hq, -, -, -⟩
      · obtain (⟨hpc, -⟩ | ⟨hpc, -⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc ins hins
        · rw [hpc1] at hpc
          cases hpc
        · rw [hpc1] at hpc
          cases hpc
        · have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          have ht1 : BPhaseOf
              { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
                false⟩ } .pj1 := by
            rw [rins] at hs ⊢
            cases hs with
            | jump k =>
              exact ⟨⟨fun r => hreg r, fun r => hlab r, fun r => hrel r, fun r => hcap r,
                fun r => hcapLab r, fun r => hmsg r, fun r => hmsgLab r, hctl'⟩,
                Or.inr ⟨_, rfl, rfl, rfl, rfl⟩⟩
          exact ih .pj1 ht1 hsorted n
      · rw [hq] at hown
        cases hown
    | pj2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    have hcore : BCore t := bPhaseOf_core ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl⟩ := hcore
    cases φ with
    | p0 =>
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨-, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hem
        cases hem
      · rw [hpc0] at hpc
        cases hpc
      · rw [hpc0] at hpc
        cases hpc
    | pc1 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | pc2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | ps0 =>
      have ht0 : BPhaseOf t .ps0 := ht
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨hpc, -⟩ | ⟨hpc, rins⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
      · rw [hpc0] at hpc
        cases hpc
      · have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          show t.ctl.filter (fun e => (M0.code p0).joinAt e.2 != some t.pc) = []
          simp only [hctl, List.filter_nil]
        have hreg0 : (t.atJoin (M0.code p0).joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin (M0.code p0).joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin (M0.code p0).joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin (M0.code p0).joinAt).pc + 1 = 5 := by
          show t.pc + 1 = 5
          rw [hpc]
        have he : e = .send 0 ⟨0, 0, 0⟩ 0 false none := by
          rw [rins] at hem
          cases hem with
          | send q0 p0r lb ch rel auth ai hA =>
            have hai : ai = none := hA
            simp only [hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and, ↓reduceIte, joinLabel,
              Nat.or_zero]
            rfl
        have ht1 : BPhaseOf
            { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
              false⟩ } .ps1 := by
          rw [rins] at hem ⊢
          cases hem with
          | send q0 p0r lb ch rel auth ai hA =>
            exact ⟨⟨fun r => hreg r, fun r => hlab r, fun r => hrel r, fun r => hcap r,
              fun r => hcapLab r, fun r => hmsg r, fun r => hmsgLab r, hctl'⟩,
              ⟨_, rfl, rfl, rfl, hpc1⟩⟩
        exact trim_step (by rw [he]; exact phaseStep_send_ps0) ht0 hhead
          (ih .ps1 ht1 htailpw n) (Thread.emit dm w hown hins hem hdm hsub)
          (by rw [he]; exact Or.inl rfl)
      · rw [hpc0] at hpc
        cases hpc
    | ps1 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | ps2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | pj1 =>
      rcases ht.2 with ⟨-, hpc1⟩ | ⟨q, hq, -, -, -⟩
      · obtain (⟨hpc, -⟩ | ⟨hpc, -⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc ins hins
        · rw [hpc1] at hpc
          cases hpc
        · rw [hpc1] at hpc
          cases hpc
        · rw [rins] at hem
          cases hem
      · rw [hq] at hown
        cases hown
    | pj2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
  | @tick t p i evs hown htk hu hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      obtain ⟨-, hown0, -⟩ := ht
      rw [hown0] at hown
      cases hown
    | pc1 =>
      have ht0 : BPhaseOf t .pc1 := ht
      obtain ⟨hcore, q, hq, hinsq, -, hpcq⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have hrd : q.ins.readsArrival = false := by
        rw [hinsq]
        rfl
      have ht1 : BPhaseOf { t with owed := some { q with ticked := true } } .pc2 :=
        ⟨hcore, _, rfl, hinsq, rfl, hpcq⟩
      exact trim_step (by rw [hrd]; exact phaseStep_tick_pc1) ht0 hhead
        (ih .pc2 ht1 htailpw n) (Thread.tick hown htk hu hsub)
        (Or.inl ⟨hw.dur q.ins q.w q.view, by rw [hrd]⟩)
    | pc2 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
    | ps0 =>
      obtain ⟨-, hown0, -⟩ := ht
      rw [hown0] at hown
      cases hown
    | ps1 =>
      have ht0 : BPhaseOf t .ps1 := ht
      obtain ⟨hcore, q, hq, hinsq, -, hpcq⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have hrd : q.ins.readsArrival = false := by
        rw [hinsq]
        rfl
      have ht1 : BPhaseOf { t with owed := some { q with ticked := true } } .ps2 :=
        ⟨hcore, _, rfl, hinsq, rfl, hpcq⟩
      exact trim_step (by rw [hrd]; exact phaseStep_tick_ps1) ht0 hhead
        (ih .ps2 ht1 htailpw n) (Thread.tick hown htk hu hsub)
        (Or.inl ⟨hw.dur q.ins q.w q.view, by rw [hrd]⟩)
    | ps2 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
    | pj1 =>
      have ht0 : BPhaseOf t .pj1 := ht
      rcases ht.2 with ⟨hown0, -⟩ | ⟨q, hq, hinsq, -, hpcq⟩
      · rw [hown0] at hown
        cases hown
      · have hpp : q = p := Option.some.inj (hq.symm.trans hown)
        subst hpp
        have hcore : BCore t := bPhaseOf_core ht0
        have hrd : q.ins.readsArrival = false := by
          rw [hinsq]
          rfl
        have ht1 : BPhaseOf { t with owed := some { q with ticked := true } } .pj2 :=
          ⟨hcore, _, rfl, hinsq, rfl, hpcq⟩
        exact trim_step (by rw [hrd]; exact phaseStep_tick_pj1) ht0 hhead
          (ih .pj2 ht1 htailpw n) (Thread.tick hown htk hu hsub)
          (Or.inl ⟨hw.dur q.ins q.w q.view, by rw [hrd]⟩)
    | pj2 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
  | @touch t p i evs hown htk hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      obtain ⟨-, hown0, -⟩ := ht
      rw [hown0] at hown
      cases hown
    | pc1 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
    | pc2 =>
      have ht0 : BPhaseOf t .pc2 := ht
      obtain ⟨hcore, q, hq, -, -, hpcq⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have ht1 : BPhaseOf { t with owed := none } .ps0 :=
        ⟨hcore, rfl, hpcq⟩
      exact trim_step phaseStep_touch_pc2 ht0 hhead (ih .ps0 ht1 htailpw n)
        (Thread.touch hown htk hsub) (Or.inl ⟨q.cell, _, rfl⟩)
    | ps0 =>
      obtain ⟨-, hown0, -⟩ := ht
      rw [hown0] at hown
      cases hown
    | ps1 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
    | ps2 =>
      have ht0 : BPhaseOf t .ps2 := ht
      obtain ⟨hcore, q, hq, -, -, hpcq⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have ht1 : BPhaseOf { t with owed := none } .pj1 :=
        ⟨hcore, Or.inl ⟨rfl, hpcq⟩⟩
      exact trim_step phaseStep_touch_ps2 ht0 hhead (ih .pj1 ht1 htailpw n)
        (Thread.touch hown htk hsub) (Or.inl ⟨q.cell, _, rfl⟩)
    | pj1 =>
      rcases ht.2 with ⟨hown0, -⟩ | ⟨q, hq, -, htkq, -⟩
      · rw [hown0] at hown
        cases hown
      · have hpp : q = p := Option.some.inj (hq.symm.trans hown)
        subst hpp
        rw [htkq] at htk
        cases htk
    | pj2 =>
      have ht0 : BPhaseOf t .pj2 := ht
      obtain ⟨hcore, q, hq, -, -, hpcq⟩ := ht
      have hpp : q = p := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have ht1 : BPhaseOf { t with owed := none } .p0 :=
        ⟨hcore, rfl, hpcq⟩
      exact trim_step phaseStep_touch_pj2 ht0 hhead (ih .p0 ht1 htailpw n)
        (Thread.touch hown htk hsub) (Or.inl ⟨q.cell, _, rfl⟩)
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hsub ih =>
    intro φ ht hsorted m
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      have ht0 : BPhaseOf t .p0 := ht
      obtain ⟨-, -, hpc0⟩ := ht
      have hpc0' : pc = 3 := by
        rw [hpcEq]
        exact hpc0
      have hstep : phaseStep .p0 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .p0 := rfl
      exact trim_step hstep ht0 hhead (ih .p0 ht0 htailpw m)
        (Thread.spec dm hown hdom hpcEq hn htr hsub)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hw.timingCell dm, w, sc, ds,
          by rw [hpc0']⟩)))))
    | pc1 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | pc2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | ps0 =>
      have ht0 : BPhaseOf t .ps0 := ht
      obtain ⟨-, -, hpc0⟩ := ht
      have hpc0' : pc = 4 := by
        rw [hpcEq]
        exact hpc0
      have hstep : phaseStep .ps0 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .ps0 := rfl
      exact trim_step hstep ht0 hhead (ih .ps0 ht0 htailpw m)
        (Thread.spec dm hown hdom hpcEq hn htr hsub)
        (Or.inr (Or.inr (Or.inl ⟨n, hw.timingCell dm, w, sc, ds, by rw [hpc0']⟩)))
    | ps1 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | ps2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
    | pj1 =>
      have ht0 : BPhaseOf t .pj1 := ht
      rcases ht.2 with ⟨-, hpc1⟩ | ⟨q, hq, -, -, -⟩
      · have hpc1' : pc = 5 := by
          rw [hpcEq]
          exact hpc1
        have hstep : phaseStep .pj1 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .pj1 := rfl
        exact trim_step hstep ht0 hhead (ih .pj1 ht0 htailpw m)
          (Thread.spec dm hown hdom hpcEq hn htr hsub)
          (Or.inr (Or.inr (Or.inl ⟨n, hw.timingCell dm, w, sc, ds, by rw [hpc1']⟩)))
      · rw [hq] at hown
        cases hown
    | pj2 =>
      obtain ⟨-, q, hq, -, -, -⟩ := ht
      rw [hq] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro φ ht _ _
    obtain (hpc | hpc | hpc) := bInv_pc (bPhaseOf_bInv ht) <;>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;>
      cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro φ ht _ _
    obtain (hpc | hpc | hpc) := bInv_pc (bPhaseOf_bInv ht) <;>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;>
      cases heq
  | @answer t i m evs hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    have hnext_e : NextForm φ (.recv 0 m) := by
      cases φ with
      | p0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
      | ps1 => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | ps2 => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | pj1 => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | pj2 => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | pc1 => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | pc2 => exact Or.inr (Or.inl ⟨m, rfl⟩)
      | ps0 => exact Or.inr (Or.inl ⟨m, rfl⟩)
    have hstep : phaseStep φ (.recv 0 m) = φ := by
      cases φ <;> rfl
    exact trim_step hstep ht hhead (ih φ ht htailpw n)
      (Thread.answer hsub) hnext_e
  | @crash t i evs hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    have hnext_e : NextForm φ .crash := by
      cases φ <;> first
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact Or.inr (Or.inr rfl)
    exact trim_step (phaseStep_crash φ) ht hhead (ih .p0 (bPhaseOf_init 0) htailpw n)
      (Thread.crash hsub) hnext_e
  | @glitch t i r v h evs hg hown hsub ih =>
    intro φ ht _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal
