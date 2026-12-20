module

public import Core.Trusted.Proofs.K3.BR.PhaseB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The phase reached by folding the dropped prefix of a thread derivation (assignment K3-PB):
  the core fields of a phased control, the list phase, the head forms a phased control can
  produce next, one trim step, and the synchronization of the folds from `p0` and from `pc1`
  over the dropped prefix of a derivation standing in phase `pc1` (the silent write stands
  before its tick, so the folds agree unless no tick or crash of the prefix has synchronized
  them).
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

/-- The head event a phased control can produce next: at `p0` the write's tick and touch, the
    send, an answer, a transient run at `3` or `4`, or a crash; while an instruction is owed,
    its tick or touch, an answer or a crash; with the write done (`ps0`), the send, an answer,
    a transient run at `4` or a crash. -/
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
    head form is the one of the starting phase). The reached phase is the fold `phaseAfter`, or,
    when the fold stands at `p0` and the control already stands in phase `pc1` (the silent write
    has run but its tick is not in the prefix), `pc1`. -/
theorem trim_step {x : Execution} {hw : Hw} {φ φ₁ : BPhaseL} {t : TCtl} {i : Nat} {e : Ev}
    {evs : List (Nat × Ev)} {n : Nat}
    (hstep : phaseStep φ e = φ₁) (hφ : BPhaseOf t φ) (hhead : ∀ p ∈ evs, i < p.1)
    (hih : ∃ φ' t', BPhaseOf t' φ' ∧
      (φ' = phaseAfter φ₁ (evs.filter (fun p => decide (p.1 < n))) ∨
        (phaseAfter φ₁ (evs.filter (fun p => decide (p.1 < n))) = .p0 ∧ φ' = .pc1)) ∧
      Thread x (M0.code p0) hw 0 t' (evs.filter (fun p => decide (n ≤ p.1))) ∧
      ∀ j e', (j, e') ∈ evs → j = n → NextForm φ' e')
    (hrebuild : Thread x (M0.code p0) hw 0 t ((i, e) :: evs)) (hnext_e : NextForm φ e) :
    ∃ φ' t', BPhaseOf t' φ' ∧
      (φ' = phaseAfter φ (((i, e) :: evs).filter (fun p => decide (p.1 < n))) ∨
        (phaseAfter φ (((i, e) :: evs).filter (fun p => decide (p.1 < n))) = .p0 ∧
          φ' = .pc1)) ∧
      Thread x (M0.code p0) hw 0 t' (((i, e) :: evs).filter (fun p => decide (n ≤ p.1))) ∧
      ∀ j e', (j, e') ∈ (i, e) :: evs → j = n → NextForm φ' e' := by
  by_cases hlt : i < n
  · obtain ⟨φ', t', hb, hph, hth', hnext⟩ := hih
    refine ⟨φ', t', hb, ?_, ?_, ?_⟩
    · rw [List.filter_cons_of_pos (p := fun p : Nat × Ev => decide (p.1 < n)) (a := (i, e))
        (decide_eq_true hlt), phaseAfter_cons, hstep]
      exact hph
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
      exact Or.inl rfl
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

/-- Folding the dropped prefix of a derivation standing in phase `pc1` from `p0` or from `pc1`
    reaches the same phase, unless no tick or crash of the prefix has synchronized the folds, in
    which case they stand at `p0` and `pc1`. -/
theorem phaseAfter_p0_pc1 {x : Execution} {hw : Hw} {t : TCtl} {evs : List (Nat × Ev)} {n : Nat}
    (ht : BPhaseOf t .pc1) (h : Thread x (M0.code p0) hw 0 t evs)
    (hsorted : evs.Pairwise (fun a b => a.1 < b.1)) :
    phaseAfter .p0 (evs.filter (fun p => decide (p.1 < n))) =
        phaseAfter .pc1 (evs.filter (fun p => decide (p.1 < n))) ∨
      (phaseAfter .p0 (evs.filter (fun p => decide (p.1 < n))) = .p0 ∧
        phaseAfter .pc1 (evs.filter (fun p => decide (p.1 < n))) = .pc1) := by
  revert ht hsorted
  induction h with
  | @done t =>
    intro _ _
    exact Or.inr ⟨rfl, rfl⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht _
    obtain ⟨-, q, hq, -, -, -⟩ := ht
    rw [hq] at hown
    exact absurd hown (Option.some_ne_none _)
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht _
    obtain ⟨-, q, hq, -, -, -⟩ := ht
    rw [hq] at hown
    exact absurd hown (Option.some_ne_none _)
  | @tick t p i evs hown htk hu hsub ih =>
    intro ht hsorted
    obtain ⟨-, q, hq, hinsq, -, -⟩ := ht
    have hpq : p = q := Option.some.inj (hown.symm.trans hq)
    subst hpq
    by_cases hi : i < n
    · have hfilt : ((i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs).filter
          (fun p => decide (p.1 < n)) =
          (i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) ::
            evs.filter (fun p => decide (p.1 < n)) :=
        List.filter_cons_of_pos (decide_eq_true hi)
      rw [hfilt, hinsq]
      exact Or.inl (by
        change phaseAfter .p0 ((i, Ev.tick 0 (hw.dur (.const 0 0) p.w p.view) false) ::
            evs.filter (fun p => decide (p.1 < n))) =
          phaseAfter .pc1 ((i, Ev.tick 0 (hw.dur (.const 0 0) p.w p.view) false) ::
            evs.filter (fun p => decide (p.1 < n)))
        rw [phaseAfter_cons, phaseAfter_cons, phaseStep_tick_p0, phaseStep_tick_pc1])
    · have hfilt : ((i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs).filter
          (fun p => decide (p.1 < n)) = evs.filter (fun p => decide (p.1 < n)) :=
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hi)
      have hnil : evs.filter (fun p => decide (p.1 < n)) = [] :=
        filter_eq_nil_of_all (fun a ha => by
          have hhead := (List.pairwise_cons.mp hsorted).1 a ha
          show decide (a.1 < n) = false
          rw [decide_eq_false_iff_not]
          omega)
      exact Or.inr (by rw [hfilt, hnil]; exact ⟨rfl, rfl⟩)
  | @touch t p i evs hown htk hsub ih =>
    intro ht _
    obtain ⟨-, q, hq, -, htickq, -⟩ := ht
    have hpq : p = q := Option.some.inj (hown.symm.trans hq)
    subst hpq
    rw [htickq] at htk
    cases htk
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hsub ih =>
    intro ht _
    obtain ⟨-, q, hq, -, -, -⟩ := ht
    rw [hq] at hown
    exact absurd hown (Option.some_ne_none _)
  | @stop t i evs dm hown hins hdom htail =>
    intro ht _
    obtain ⟨-, q, hq, -, -, -⟩ := ht
    rw [hq] at hown
    exact absurd hown (Option.some_ne_none _)
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro ht _
    obtain ⟨-, q, hq, -, -, -⟩ := ht
    rw [hq] at hown
    exact absurd hown (Option.some_ne_none _)
  | @answer t i m evs hsub ih =>
    intro ht hsorted
    by_cases hi : i < n
    · have hfilt : ((i, Ev.recv 0 m) :: evs).filter (fun p => decide (p.1 < n)) =
          (i, Ev.recv 0 m) :: evs.filter (fun p => decide (p.1 < n)) :=
        List.filter_cons_of_pos (decide_eq_true hi)
      have hs0 : phaseStep .p0 (.recv 0 m) = .p0 := rfl
      have hs1 : phaseStep .pc1 (.recv 0 m) = .pc1 := rfl
      rw [hfilt, phaseAfter_cons, phaseAfter_cons, hs0, hs1]
      exact ih ht (List.pairwise_cons.mp hsorted).2
    · have hfilt : ((i, Ev.recv 0 m) :: evs).filter (fun p => decide (p.1 < n)) =
          evs.filter (fun p => decide (p.1 < n)) :=
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hi)
      rw [hfilt]
      exact ih ht (List.pairwise_cons.mp hsorted).2
  | @crash t i evs hsub ih =>
    intro ht hsorted
    by_cases hi : i < n
    · have hfilt : ((i, Ev.crash) :: evs).filter (fun p => decide (p.1 < n)) =
          (i, Ev.crash) :: evs.filter (fun p => decide (p.1 < n)) :=
        List.filter_cons_of_pos (decide_eq_true hi)
      rw [hfilt, phaseAfter_cons, phaseAfter_cons, phaseStep_crash .p0, phaseStep_crash .pc1]
      exact Or.inl rfl
    · have hfilt : ((i, Ev.crash) :: evs).filter (fun p => decide (p.1 < n)) =
          evs.filter (fun p => decide (p.1 < n)) :=
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hi)
      have hnil : evs.filter (fun p => decide (p.1 < n)) = [] :=
        filter_eq_nil_of_all (fun a ha => by
          have hhead := (List.pairwise_cons.mp hsorted).1 a ha
          show decide (a.1 < n) = false
          rw [decide_eq_false_iff_not]
          omega)
      exact Or.inr (by rw [hfilt, hnil]; exact ⟨rfl, rfl⟩)
  | @glitch t i r v h evs hg hown hsub ih =>
    intro ht _
    obtain ⟨-, q, hq, -, -, -⟩ := ht
    rw [hq] at hown
    exact absurd hown (Option.some_ne_none _)

end Gabbro.Core.Goal
