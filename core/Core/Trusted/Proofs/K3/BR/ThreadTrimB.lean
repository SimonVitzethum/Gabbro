module

public import Core.Trusted.Proofs.K3.BR.PhaseB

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

/-- The core fields of a phased control. -/
theorem bPhaseOf_core {t : TCtl} {φ : BPhaseL} (h : BPhaseOf t φ) : BCore t := by
  cases φ <;> exact h.1

/-- The list phase reached from `φ` over the second components of `evs`. -/
def phaseAfter (φ : BPhaseL) (evs : List (Nat × Ev)) : BPhaseL :=
  evs.foldl (fun φ p => phaseStep φ p.2) φ

/-- Appending the head of a list advances the reached phase by one event step. -/
theorem phaseAfter_cons (φ : BPhaseL) (p : Nat × Ev) (l : List (Nat × Ev)) :
    phaseAfter φ (p :: l) = phaseAfter (phaseStep φ p.2) l := rfl

/-- Filtering a list by a predicate holding nowhere yields the empty list. -/
theorem filter_eq_nil_of_all {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, h a List.mem_cons_self,
      if_neg (by exact Bool.false_ne_true)]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Filtering a list by a predicate holding everywhere yields the list. -/
theorem filter_eq_self_of_all {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, if_pos (h a List.mem_cons_self)]
    exact congrArg (a :: ·) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- The head event a phased control can produce next: at `p0` the send, an answer, a transient run
    at `0` or a crash; while an instruction is owed, its tick or touch, an answer or a crash; with
    the jump outstanding after the send's touch, also a transient run at `1`. -/
def NextForm : BPhaseL → Ev → Prop
  | .p0 => fun e => (∃ d, e = .tick 0 d false) ∨ (∃ cell w, e = .touch 0 cell w) ∨
      e = .send 0 ⟨0, 0, 0⟩ 0 false none ∨ (∃ m, e = .recv 0 m) ∨
      (∃ n cell w sc ds, e = .spec 0 3 n cell w sc ds) ∨
      (∃ n cell w sc ds, e = .spec 0 4 n cell w sc ds) ∨ e = .crash
  | .ps1 => fun e => (∃ d, e = .tick 0 d false) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash
  | .ps2 => fun e => (∃ cell w, e = .touch 0 cell w) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash
  | .pc1 => fun e => (∃ d, e = .tick 0 d false) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash
  | .pc2 => fun e => (∃ cell w, e = .touch 0 cell w) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash
  | .ps0 => fun e => e = .send 0 ⟨0, 0, 0⟩ 0 false none ∨ (∃ m, e = .recv 0 m) ∨
      (∃ n cell w sc ds, e = .spec 0 4 n cell w sc ds) ∨ e = .crash
  | .pj1 => fun e => (∃ d, e = .tick 0 d false) ∨ (∃ m, e = .recv 0 m) ∨
      (∃ n cell w sc ds, e = .spec 0 5 n cell w sc ds) ∨ e = .crash
  | .pj2 => fun e => (∃ cell w, e = .touch 0 cell w) ∨ (∃ m, e = .recv 0 m) ∨ e = .crash

/-- One event step of a trim: with the successor in phase `φ₁` after the head event, the split at
    `n` either goes through the induction hypothesis on the tail (`i < n`, the head moves to the
    dropped prefix) or stops before the head (`n ≤ i`, the whole derivation is the suffix and the
    head form is the one of the starting phase). -/
theorem trim_step {x : Execution} {hw : Hw} {φ φ₁ : BPhaseL} {t : TCtl} {i : Nat} {e : Ev}
    {evs : List (Nat × Ev)} {n : Nat}
    (hstep : phaseStep φ e = φ₁) (hφ : BPhaseOf t φ) (hhead : ∀ p ∈ evs, i < p.1)
    (hih : ∃ φ' t', BPhaseOf t' φ' ∧
      φ' = phaseAfter φ₁ (evs.filter (fun p => decide (p.1 < n))) ∧
      Thread x (M0.code p0) hw 0 t' (evs.filter (fun p => decide (n ≤ p.1))) ∧
      ∀ j e', (j, e') ∈ evs → j = n → NextForm φ' e')
    (hrebuild : Thread x (M0.code p0) hw 0 t ((i, e) :: evs)) (hnext_e : NextForm φ e) :
    ∃ φ' t', BPhaseOf t' φ' ∧
      φ' = phaseAfter φ (((i, e) :: evs).filter (fun p => decide (p.1 < n))) ∧
      Thread x (M0.code p0) hw 0 t' (((i, e) :: evs).filter (fun p => decide (n ≤ p.1))) ∧
      ∀ j e', (j, e') ∈ (i, e) :: evs → j = n → NextForm φ' e' := by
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

/-- Trimming a thread derivation at `n`: the control reaches the phase the dropped events fold to,
    the remaining events derive from there, and the event at `n`, if any, has the head form of the
    phase reached. -/
theorem thread_trim_head {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)},
      Thread x (M0.code p0) hw 0 t evs → ∀ (φ : BPhaseL), BPhaseOf t φ →
      evs.Pairwise (fun a b => a.1 < b.1) → ∀ n : Nat,
      ∃ φ' t', BPhaseOf t' φ' ∧ φ' = phaseAfter φ (evs.filter (fun p => decide (p.1 < n))) ∧
        Thread x (M0.code p0) hw 0 t' (evs.filter (fun p => decide (n ≤ p.1))) ∧
        ∀ i e, (i, e) ∈ evs → i = n → NextForm φ' e := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro φ ht _ n
    exact ⟨φ, t, ht, rfl, Thread.done t, fun i e hmem _ => absurd hmem List.not_mem_nil⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro φ ht hsorted n
    have hcore : BCore t := bPhaseOf_core ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl⟩ := hcore
    cases φ with
    | p0 =>
      have ht0 : BPhaseOf t .p0 := ht
      obtain ⟨-, -, hpc0⟩ := ht
      obtain (⟨hpc3, rins⟩ | ⟨-, rins⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | const r v =>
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
              rfl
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
              exact Thread.silent dm w hown hins hs hdm hsub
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
              subst hi
              cases hsub with
              | tick hown' htk' hu' hsub' =>
                rcases List.mem_cons.mp hmem with hpair | htail
                · cases hpair
                  exact Or.inl ⟨_, rfl⟩
                · have hhead := (List.pairwise_cons.mp hsorted).1 (i, e) htail
                  omega
              | touch hown' htk' hsub' => cases htk'
              | emit hown' hins' hem' hdm' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | silent hown' hins' hs' hdm' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | spec hown' hdom' hpcEq' hn' htr' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | answer hsub' =>
                rcases List.mem_cons.mp hmem with hpair | htail
                · cases hpair
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
                · have hhead := (List.pairwise_cons.mp hsorted).1 (i, e) htail
                  omega
              | crash hsub' =>
                rcases List.mem_cons.mp hmem with hpair | htail
                · cases hpair
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                · have hhead := (List.pairwise_cons.mp hsorted).1 (i, e) htail
                  omega
              | glitch hg hown' hsub' =>
                rw [hc] at hg
                cases hg
              | stop hown' hins' hdom' htail' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                rw [hpc4, p0_code_instr] at hins'
                simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
              | stopCrash hown' hins' hdom' htail' hsub' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                rw [hpc4, p0_code_instr] at hins'
                simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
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
            have htickmem : (nextIndex x evs, Ev.tick 0 (hw.dur (.const 0 0) w
                (t.view (.const 0 0))) false) ∈ evs := by
              cases hsub with
              | tick hown' htk' hu' hsub' => exact List.mem_cons_self
              | touch hown' htk' hsub' => cases htk'
              | emit hown' hins' hem' hdm' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | silent hown' hins' hs' hdm' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | spec hown' hdom' hpcEq' hn' htr' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | answer hsub' =>
                rcases List.mem_cons.mp (show (nextIndex x evs, Ev.tick 0
                    (hw.dur (.const 0 0) w (t.view (.const 0 0))) false) ∈
                    (nextIndex x evs, Ev.recv 0 _) :: evs from List.mem_cons_self) with hpair | _
                | answer2 => cases hpair
              | crash hsub' =>
                rcases List.mem_cons.mp (show (nextIndex x evs, Ev.tick 0
                    (hw.dur (.const 0 0) w (t.view (.const 0 0))) false) ∈
                    (nextIndex x evs, Ev.crash) :: evs from List.mem_cons_self) with hpair | _
                | crash2 => cases hpair
              | glitch hg hown' hsub' =>
                rw [hc] at hg
                cases hg
              | stop hown' hins' hdom' htail' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                rw [hpc4, p0_code_instr] at hins'
                simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
              | stopCrash hown' hins' hdom' htail' hsub' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                rw [hpc4, p0_code_instr] at hins'
                simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
            have hfilter : evs.filter (fun p => decide (p.1 < n)) =
                (nextIndex x evs, Ev.tick 0 (hw.dur (.const 0 0) w
                  (t.view (.const 0 0))) false) ::
                  (evs.filter (fun p => decide (p.1 < n))).tail := by
              cases hsub with
              | tick hown' htk' hu' hsub' =>
                rw [List.filter_cons_of_pos (decide_eq_true (show nextIndex x evs < n by omega))]
                rfl
              | touch hown' htk' hsub' => cases htk'
              | emit hown' hins' hem' hdm' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | silent hown' hins' hs' hdm' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | spec hown' hdom' hpcEq' hn' htr' hsub' =>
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
                rw [hqe] at hown'
                cases hown'
              | answer hsub' =>
                rcases List.mem_cons.mp (show (nextIndex x evs, Ev.tick 0
                    (hw.dur (.const 0 0) w (t.view (.const 0 0))) false) ∈
                    (nextIndex x evs, Ev.recv 0 _) :: evs from List.mem_cons_self) with hpair | _
                | answer2 => cases hpair
              | crash hsub' =>
                rcases List.mem_cons.mp (show (nextIndex x evs, Ev.tick 0
                    (hw.dur (.const 0 0) w (t.view (.const 0 0))) false) ∈
                    (nextIndex x evs, Ev.crash) :: evs from List.mem_cons_self) with hpair | _
                | crash2 => cases hpair
              | glitch hg hown' hsub' =>
                rw [hc] at hg
                cases hg
              | stop hown' hins' hdom' htail' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                rw [hpc4, p0_code_instr] at hins'
                simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
              | stopCrash hown' hins' hdom' htail' hsub' =>
                have hpc4 : ({ ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                    owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                      ((t.atJoin (M0.code p0).joinAt).put 0 0
                        (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                      hw.timingCell dm, w, false⟩ } : TCtl).pc = 4 := by
                  show t.pc + 1 = 4
                  rw [hpc3]
                rw [hpc4, p0_code_instr] at hins'
                simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte] at hins'
                cases hins'
            rw [hph, hfilter, phaseAfter_cons, phaseStep_tick_p0, phaseAfter_cons]
            rfl
        · rw [rins] at hs
          cases hs
        · rcases hpc0 with h3 | h4 <;> omega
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
      have ht0 : BPhaseOf t .p0 := ht
      rcases ht.2 with ⟨-, hpc0⟩ | ⟨q, hq, -, -, -⟩ | ⟨q, hq, -, -, -⟩
      · obtain (⟨-, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
        · rw [rins] at hem
          cases hem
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
          exact trim_step (by rw [he]; exact phaseStep_send_p0) ht0 hhead
            (ih .ps1 ht1 htailpw n) (Thread.emit dm w hown hins hem hdm hsub)
            (by rw [he]; exact Or.inr (Or.inr (Or.inl rfl)))
        · rcases hpc0 with h3 | h4 <;> omega
      · rw [hq] at hown
        cases hown
      · rw [hq] at hown
        cases hown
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
      have ht0 : BPhaseOf t .p0 := ht
      rcases ht.2 with ⟨hown0, -⟩ | ⟨q, hq, hinsq, -, hpcq⟩ | ⟨q, hq, -, htkq, -⟩
      · rw [hown0] at hown
        cases hown
      · have hpp : q = p := Option.some.inj (hq.symm.trans hown)
        subst hpp
        have hcore : BCore t := bPhaseOf_core ht0
        have hrd : q.ins.readsArrival = false := by
          rw [hinsq]
          rfl
        have ht1 : BPhaseOf { t with owed := some { q with ticked := true } } .p0 :=
          ⟨hcore, Or.inr (Or.inr ⟨{ q with ticked := true }, rfl, hinsq, rfl, hpcq⟩)⟩
        exact trim_step (by rw [hrd]; rfl) ht0 hhead
          (ih .p0 ht1 htailpw n) (Thread.tick hown htk hu hsub)
          (Or.inl ⟨hw.dur q.ins q.w q.view, by rw [hrd]⟩)
      · have hpp : q = p := Option.some.inj (hq.symm.trans hown)
        subst hpp
        rw [htkq] at htk
        cases htk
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
      have ht0 : BPhaseOf t .p0 := ht
      rcases ht.2 with ⟨hown0, -⟩ | ⟨q, hq, -, htkq, -⟩ | ⟨q, hq, -, -, hpcq⟩
      · rw [hown0] at hown
        cases hown
      · have hpp : q = p := Option.some.inj (hq.symm.trans hown)
        subst hpp
        rw [htkq] at htk
        cases htk
      · have hpp : q = p := Option.some.inj (hq.symm.trans hown)
        subst hpp
        have hcore : BCore t := bPhaseOf_core ht0
        have ht1 : BPhaseOf { t with owed := none } .p0 :=
          ⟨hcore, Or.inl ⟨rfl, Or.inr hpcq⟩⟩
        exact trim_step rfl ht0 hhead (ih .p0 ht1 htailpw n)
          (Thread.touch hown htk hsub) (Or.inr (Or.inl ⟨q.cell, _, rfl⟩))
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
        ⟨hcore, Or.inl ⟨rfl, Or.inl hpcq⟩⟩
      exact trim_step phaseStep_touch_pj2 ht0 hhead (ih .p0 ht1 htailpw n)
        (Thread.touch hown htk hsub) (Or.inl ⟨q.cell, _, rfl⟩)
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hsub ih =>
    intro φ ht hsorted m
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hsorted
    cases φ with
    | p0 =>
      have ht0 : BPhaseOf t .p0 := ht
      rcases ht.2 with ⟨hown0, hpc0⟩ | ⟨q, hq, -, -, -⟩ | ⟨q, hq, -, -, -⟩
      · rcases hpc0 with hpc0 | hpc0
        · have hpc0' : pc = 3 := by
            rw [hpcEq]
            exact hpc0
          have hstep : phaseStep .p0 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .p0 := rfl
          exact trim_step hstep ht0 hhead (ih .p0 ht0 htailpw m)
            (Thread.spec dm hown hdom hpcEq hn htr hsub)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hw.timingCell dm, w, sc, ds,
              by rw [hpc0']⟩)))))
        · have hpc0' : pc = 4 := by
            rw [hpcEq]
            exact hpc0
          have hstep : phaseStep .p0 (.spec 0 pc n (hw.timingCell dm) w sc ds) = .p0 := rfl
          exact trim_step hstep ht0 hhead (ih .p0 ht0 htailpw m)
            (Thread.spec dm hown hdom hpcEq hn htr hsub)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hw.timingCell dm, w, sc, ds,
              by rw [hpc0']⟩))))))
      · rw [hq] at hown
        cases hown
      · rw [hq] at hown
        cases hown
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
