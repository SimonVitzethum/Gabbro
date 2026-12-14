module

public import Core.Trusted.Proofs.K3.M1.FamB6.RefBPhaseF1B
public import Core.Trusted.Proofs.K3.BR.ThreadTrimB
public import Core.Trusted.Proofs.K3.M1.FamB4.PortableSimB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4
open Gabbro.Core.IdealRun

/-!
  Trimming a thread derivation at a family program to a prefix (assignment K3-W1e):
  from a control in a phase (`f1BPhaseOf`), the derivation splits at index `n` into
  the events before `n`, after which the control stands in the phase the list fold
  reaches, and the derivation of the remaining events; the event standing exactly at
  `n` (if any) has the head form of that phase. The send is the only emitting
  instruction and the jump the only silent one; a stop never stands at the head or
  just after it. The `p0` original is `Proofs/K3/BR/ThreadTrimB.lean`.
  -/

/-- The head event a phased control at a family program can produce next. -/
def NextFormF1 (head lbl ch : Nat) : BPhaseL → Ev → Prop
  | .p0 => fun e => e = .send 0 ⟨0, lbl, 0⟩ ch false none ∨ (∃ m, e = .recv 0 m) ∨
      (∃ n cell w sc ds, e = .spec 0 head n cell w sc ds) ∨ e = .crash
  | .ps1 => fun e => (∃ d, e = .tick 0 d false) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash
  | .ps2 => fun e => (∃ cell w, e = .touch 0 cell w) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash
  | .pj1 => fun e => (∃ d, e = .tick 0 d false) ∨ (∃ m, e = .recv 0 m) ∨
      (∃ n cell w sc ds, e = .spec 0 (head + 1) n cell w sc ds) ∨ e = .crash
  | .pj2 => fun e => (∃ cell w, e = .touch 0 cell w) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash

/-- The core fields of a phased control at a family program. -/
theorem f1BPhaseOf_core {head lbl ch : Nat} {t : TCtl} {φ : BPhaseL}
    (h : f1BPhaseOf head lbl ch t φ) : BCore t := by
  cases φ <;> exact h.1

/-- One event step of a trim at a family program. -/
theorem f1_trim_step {C : Code} {head lbl ch : Nat} {x : Execution} {hw : Hw}
    {φ φ₁ : BPhaseL} {t : TCtl} {i : Nat} {e : Ev}
    {evs : List (Nat × Ev)} {n : Nat}
    (hstep : phaseStep φ e = φ₁) (hφ : f1BPhaseOf head lbl ch t φ)
    (hhead : ∀ p ∈ evs, i < p.1)
    (hih : ∃ φ' t', f1BPhaseOf head lbl ch t' φ' ∧
      φ' = phaseAfter φ₁ (evs.filter (fun p => decide (p.1 < n))) ∧
      Thread x C hw 0 t' (evs.filter (fun p => decide (n ≤ p.1))) ∧
      ∀ j e', (j, e') ∈ evs → j = n → NextFormF1 head lbl ch φ' e')
    (hrebuild : Thread x C hw 0 t ((i, e) :: evs)) (hnext_e : NextFormF1 head lbl ch φ e) :
    ∃ φ' t', f1BPhaseOf head lbl ch t' φ' ∧
      φ' = phaseAfter φ (((i, e) :: evs).filter (fun p => decide (p.1 < n))) ∧
      Thread x C hw 0 t' (((i, e) :: evs).filter (fun p => decide (n ≤ p.1))) ∧
      ∀ j e', (j, e') ∈ (i, e) :: evs → j = n → NextFormF1 head lbl ch φ' e' := by
  by_cases hlt : i < n
  · obtain ⟨φ', t', hb, hph, hth', hnext⟩ := hih
    refine ⟨φ', t', hb, ?_, ?_, ?_⟩
    · rw [hph, List.filter_cons_of_pos (p := fun p : Nat × Ev => decide (p.1 < n)) (a := (i, e))
        (decide_eq_true hlt), phaseAfter_cons, hstep]
    · rwa [List.filter_cons_of_neg (p := fun p : Nat × Ev => decide (n ≤ p.1))
        (by simp only [decide_eq_true_eq]; show ¬ n ≤ i; omega)]
    · intro j e' hmem hj
      rcases List.mem_cons.mp hmem with hpair | htail
      · cases hpair
        exfalso
        omega
      · exact hnext j e' htail hj
  · refine ⟨φ, t, hφ, ?_, ?_, ?_⟩
    · have hnil : ((i, e) :: evs).filter (fun p => decide (p.1 < n)) = [] :=
        filter_eq_nil_of_all (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · show decide (i < n) = false
            rw [decide_eq_false_iff_not]
            exact hlt
          · have hi1 : i < p.1 := hhead p hp
            show decide (p.1 < n) = false
            rw [decide_eq_false_iff_not]
            omega)
      rw [hnil]
      rfl
    · have hself : ((i, e) :: evs).filter (fun p => decide (n ≤ p.1)) = (i, e) :: evs :=
        filter_eq_self_of_all (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · show decide (n ≤ i) = true
            exact decide_eq_true (by omega)
          · have hi1 : i < p.1 := hhead p hp
            show decide (n ≤ p.1) = true
            exact decide_eq_true (by omega))
      rwa [hself]
    · intro j e' hmem hj
      rcases List.mem_cons.mp hmem with hpair | htail
      · cases hpair
        exact hnext_e
      · have hi1 : i < j := hhead (j, e') htail
        exfalso
        omega

/-- Trimming a thread derivation at a family program at `n`. -/
theorem f1_thread_trim_head {C : Code} {head lbl ch : Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)},
      Thread x C hw 0 t evs → ∀ (φ : BPhaseL), f1BPhaseOf head lbl ch t φ →
      evs.Pairwise (fun a b => a.1 < b.1) → ∀ n : Nat,
      ∃ φ' t', f1BPhaseOf head lbl ch t' φ' ∧
        φ' = phaseAfter φ (evs.filter (fun p => decide (p.1 < n))) ∧
        Thread x C hw 0 t' (evs.filter (fun p => decide (n ≤ p.1))) ∧
        ∀ i e, (i, e) ∈ evs → i = n → NextFormF1 head lbl ch φ' e := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro φ ht _ n
    exact ⟨φ, t, ht, rfl, Thread.done t, fun i e hmem _ => absurd hmem List.not_mem_nil⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro φ ht hsorted n
    have hcore : BCore t := f1BPhaseOf_core ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl⟩ := hcore
    cases φ with
    | p0 =>
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨-, rins⟩ | ⟨hpc, -⟩) := hInstr t.pc ins hins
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
      · obtain (⟨hpc, -⟩ | ⟨-, rins⟩) := hInstr t.pc ins hins
        · rw [hpc1] at hpc
          cases hpc
        · have hctl' : (t.atJoin C.joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          have ht1 : f1BPhaseOf head lbl ch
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
    have hcore : BCore t := f1BPhaseOf_core ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl⟩ := hcore
    cases φ with
    | p0 =>
      have ht0 : f1BPhaseOf head lbl ch t .p0 := ht
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨hpc, rins⟩ | ⟨hpc, -⟩) := hInstr t.pc ins hins
      · have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = head + 1 := by
          show t.pc + 1 = head + 1
          rw [hpc]
        have he : e = .send 0 ⟨0, lbl, 0⟩ ch false none := by
          rw [rins] at hem
          cases hem with
          | send q0 p0r lb ch0 rel auth ai hA =>
            have hai : ai = none := hA
            simp only [hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or]
            rfl
        have ht1 : f1BPhaseOf head lbl ch
            { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell dm, w,
              false⟩ } .ps1 := by
          rw [rins] at hem ⊢
          cases hem with
          | send q0 p0r lb ch0 rel auth ai hA =>
            exact ⟨⟨fun r => hreg r, fun r => hlab r, fun r => hrel r, fun r => hcap r,
              fun r => hcapLab r, fun r => hmsg r, fun r => hmsgLab r, hctl'⟩,
              ⟨_, rfl, rfl, rfl, hpc1⟩⟩
        exact f1_trim_step (by rw [he]; exact phaseStep_send_p0) ht0 hhead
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
      · obtain (⟨hpc, -⟩ | ⟨-, rins⟩) := hInstr t.pc ins hins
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
  | @tick t pd i evs hown htk hu hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      obtain ⟨-, hown0, -⟩ := ht
      rw [hown0] at hown
      cases hown
    | ps1 =>
      have ht0 : f1BPhaseOf head lbl ch t .ps1 := ht
      obtain ⟨hcore, q, hq, hinsq, -, hpcq⟩ := ht
      have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have hrd : q.ins.readsArrival = false := by
        rw [hinsq]
        rfl
      have ht1 : f1BPhaseOf head lbl ch { t with owed := some { q with ticked := true } } .ps2 :=
        ⟨hcore, _, rfl, hinsq, rfl, hpcq⟩
      exact f1_trim_step (by rw [hrd]; exact phaseStep_tick_ps1) ht0 hhead
        (ih .ps2 ht1 htailpw n) (Thread.tick hown htk hu hsub)
        (Or.inl ⟨hw.dur q.ins q.w q.view, by rw [hrd]⟩)
    | ps2 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
    | pj1 =>
      have ht0 : f1BPhaseOf head lbl ch t .pj1 := ht
      rcases ht.2 with ⟨hown0, -⟩ | ⟨q, hq, hinsq, -, hpcq⟩
      · rw [hown0] at hown
        cases hown
      · have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
        subst hpp
        have hcore : BCore t := f1BPhaseOf_core ht0
        have hrd : q.ins.readsArrival = false := by
          rw [hinsq]
          rfl
        have ht1 : f1BPhaseOf head lbl ch { t with owed := some { q with ticked := true } } .pj2 :=
          ⟨hcore, _, rfl, hinsq, rfl, hpcq⟩
        exact f1_trim_step (by rw [hrd]; exact phaseStep_tick_pj1) ht0 hhead
          (ih .pj2 ht1 htailpw n) (Thread.tick hown htk hu hsub)
          (Or.inl ⟨hw.dur q.ins q.w q.view, by rw [hrd]⟩)
    | pj2 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
  | @touch t pd i evs hown htk hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      obtain ⟨-, hown0, -⟩ := ht
      rw [hown0] at hown
      cases hown
    | ps1 =>
      obtain ⟨-, q, hq, -, htkq, -⟩ := ht
      have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
      subst hpp
      rw [htkq] at htk
      cases htk
    | ps2 =>
      have ht0 : f1BPhaseOf head lbl ch t .ps2 := ht
      obtain ⟨hcore, q, hq, -, -, hpcq⟩ := ht
      have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have ht1 : f1BPhaseOf head lbl ch { t with owed := none } .pj1 :=
        ⟨hcore, Or.inl ⟨rfl, hpcq⟩⟩
      exact f1_trim_step phaseStep_touch_ps2 ht0 hhead (ih .pj1 ht1 htailpw n)
        (Thread.touch hown htk hsub) (Or.inl ⟨q.cell, _, rfl⟩)
    | pj1 =>
      rcases ht.2 with ⟨hown0, -⟩ | ⟨q, hq, -, htkq, -⟩
      · rw [hown0] at hown
        cases hown
      · have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
        subst hpp
        rw [htkq] at htk
        cases htk
    | pj2 =>
      have ht0 : f1BPhaseOf head lbl ch t .pj2 := ht
      obtain ⟨hcore, q, hq, -, -, hpcq⟩ := ht
      have hpp : q = pd := Option.some.inj (hq.symm.trans hown)
      subst hpp
      have ht1 : f1BPhaseOf head lbl ch { t with owed := none } .p0 :=
        ⟨hcore, rfl, hpcq⟩
      exact f1_trim_step phaseStep_touch_pj2 ht0 hhead (ih .p0 ht1 htailpw n)
        (Thread.touch hown htk hsub) (Or.inl ⟨q.cell, _, rfl⟩)
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hsub ih =>
    intro φ ht hsorted m
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      have ht0 : f1BPhaseOf head lbl ch t .p0 := ht
      obtain ⟨-, hown0, hpc0⟩ := ht
      have hpc0' : pc = head := by
        rw [hpcEq]
        exact hpc0
      have hstep : phaseStep .p0 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .p0 := rfl
      exact f1_trim_step hstep ht0 hhead (ih .p0 ht0 htailpw m)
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
      have ht0 : f1BPhaseOf head lbl ch t .pj1 := ht
      rcases ht.2 with ⟨-, hpc1⟩ | ⟨q, hq, -, -, -⟩
      · have hpc1' : pc = head + 1 := by
          rw [hpcEq]
          exact hpc1
        have hstep : phaseStep .pj1 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .pj1 := rfl
        exact f1_trim_step hstep ht0 hhead (ih .pj1 ht0 htailpw m)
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
    have hpc : t.pc = head ∨ t.pc = head + 1 := f1BInv_pc (f1BPhaseOf_f1BInv ht)
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro φ ht _ _
    have hpc : t.pc = head ∨ t.pc = head + 1 := f1BInv_pc (f1BPhaseOf_f1BInv ht)
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    have hnext_e : NextFormF1 head lbl ch φ (.recv 0 m) := by
      cases φ <;> exact Or.inr (Or.inl ⟨m, rfl⟩)
    have hstep : phaseStep φ (.recv 0 m) = φ := by
      cases φ <;> rfl
    exact f1_trim_step hstep ht hhead (ih φ ht htailpw n)
      (Thread.answer hsub) hnext_e
  | @crash t i evs hsub ih =>
    intro φ ht hsorted n
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    have hnext_e : NextFormF1 head lbl ch φ .crash := by
      cases φ <;> first
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact Or.inr (Or.inr rfl)
    exact f1_trim_step (phaseStep_crash φ) ht hhead (ih .p0 (f1BPhaseOf_init hentry 0) htailpw n)
      (Thread.crash hsub) hnext_e
  | @glitch t i r v h evs hg hown hsub ih =>
    intro φ ht _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.FamB6
