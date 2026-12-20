module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBExec
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Draws
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The probabilistic legs over B of `p_term` that the classification carries
  (assignment K3-W8): the random weights are positive and the expected-steps bound
  holds, since a crash-free execution of `p_term` has at most sixty-five ticks.
  The termination conjunct (which needs progress extensions) is not proved here.
-/

/-- Some fill of a pick is the pick itself: fill with the payload the pick already
    carries (and nothing at all when the new event is no received answer). -/
theorem probFillB_self (dom0 : Ctx → Nat) (hh : List Execution) (x : Execution) :
    ∃ d, fillB dom0 hh x d = x := by
  cases hne : newEvent dom0 hh x with
  | none => exact ⟨0, by simp only [fillB, hne]⟩
  | some e =>
      cases e with
      | recv c m =>
          have hlt : (lastExec dom0 hh).size < x.size := by
            by_contra hc
            have hne2 := hne
            simp only [newEvent, hc, ↓reduceIte, ↓reduceCtorEq] at hne2
          have hlast : x.event (x.size - 1) = some (Ev.recv c m) := by
            have hne2 := hne
            simp only [newEvent, hlt, ↓reduceIte] at hne2
            exact hne2
          refine ⟨m.payload, ?_⟩
          have hfun : (fun i => if i = x.size - 1 then
              some (Ev.recv c { m with payload := m.payload }) else x.event i) = x.event := by
            funext i
            by_cases hi2 : i = x.size - 1
            · subst hi2
              rw [if_pos rfl, hlast]
            · simp only [hi2, ↓reduceIte]
          simp only [fillB, hne]
          cases x
          simp only [hfun]
      | _ => exact ⟨0, by simp only [fillB, hne]⟩

/-- Every element of a chain a valid adversary reaches is an execution. -/
theorem reached_mem_execs {E : Execution → Prop} {decl : Decl} {dom0 : Ctx → Nat}
    {A : AdversaryB} (hvalid : A.Valid E decl dom0) :
    ∀ {hs : List Execution}, ReachedB decl dom0 A hs → ∀ {x : Execution},
      x ∈ hs → E x := by
  intro hs hr
  induction hr with
  | nil =>
    intro x hx
    cases hx
  | @step h d hd hpre ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih hx
    · simp only [List.mem_singleton] at hx
      cases hrnd : rndB decl dom0 h (A h) with
      | none =>
        simp only [hrnd] at hx
        obtain ⟨d0, hd0⟩ := probFillB_self dom0 h (A h)
        have hdraw : Drawable (rndB decl dom0 h (A h)) d0 := by
          rw [hrnd]
          exact fun ws hw => by cases hw
        rw [hx, ← hd0]
        exact (hvalid h d0 hpre hdraw).2.2
      | some ws =>
        simp only [hrnd] at hx
        rw [hx]
        exact (hvalid h d hpre hd).2.2

/-- Every execution before the first crash or fault is crash-free. -/
theorem mem_beforeHwB_crashfree : ∀ {hh : List Execution} {x : Execution},
    x ∈ beforeHwB hh → ∀ i, x.event i ≠ some .crash := by
  classical
  intro hh
  induction hh with
  | nil =>
    intro x hx
    cases hx
  | cons a hh ih =>
    intro x hx
    by_cases ha : decide (∀ i, a.event i ≠ some .crash ∧
        ∀ l v, a.event i ≠ some (.fault l v)) = true
    · have ha' : ∀ i, a.event i ≠ some .crash ∧ ∀ l v, a.event i ≠ some (.fault l v) := by
        simpa only [decide_eq_true_eq] using ha
      simp only [beforeHwB, List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact fun i hi => (ha' i).1 hi
      · exact ih hx
    · have haf : decide (∀ i, a.event i ≠ some .crash ∧
          ∀ l v, a.event i ≠ some (.fault l v)) = false := by
        cases h2 : decide (∀ i, a.event i ≠ some .crash ∧
            ∀ l v, a.event i ≠ some (.fault l v)) with
        | false => rfl
        | true => exact absurd h2 ha
      simp only [beforeHwB, List.takeWhile_cons, haf, ↓reduceIte] at hx
      cases hx

/-- The last execution of a nonempty chain is in the chain. -/
theorem lastExec_mem {dom0 : Ctx → Nat} {l : List Execution} (h : l ≠ []) :
    lastExec dom0 l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => exact List.mem_cons_self
    | cons b l =>
      have heq : lastExec dom0 (a :: b :: l) = lastExec dom0 (b :: l) := rfl
      rw [heq]
      exact List.mem_cons_of_mem a (ih (List.cons_ne_nil _ _))

/-- The last execution of a chain prefix before the first crash or fault is an
    execution of `p_term` with at most sixty-five ticks. -/
theorem pTerm_beforeHwB_actsOf_le {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) {A : AdversaryB}
    (hvalid : A.Valid (M.execsB p_term h) (M.decl p_term) (M.initDom p_term))
    {hh : List Execution} (hr : ReachedB (M.decl p_term) (M.initDom p_term) A hh) :
    (lastExec (M.initDom p_term) (beforeHwB hh)).actsOf 0 ≤ 65 := by
  by_cases hne : beforeHwB hh = []
  · rw [hne]
    simp only [lastExec, Execution.actsOf, Execution.ofList, List.length_nil,
      List.range_zero, List.filter_nil]
    exact Nat.zero_le _
  · have h1 : lastExec (M.initDom p_term) (beforeHwB hh) ∈ beforeHwB hh :=
      lastExec_mem hne
    have hmem : lastExec (M.initDom p_term) (beforeHwB hh) ∈ hh :=
      List.takeWhile_subset _ h1
    have hexec : M.execsB p_term h (lastExec (M.initDom p_term) (beforeHwB hh)) :=
      reached_mem_execs hvalid hr hmem
    have hcrashfree : ∀ i, (lastExec (M.initDom p_term) (beforeHwB hh)).event i ≠
        some .crash :=
      mem_beforeHwB_crashfree h1
    exact (pTerm_b_class hE hrows hexec).2 hcrashfree

/-- The expected-steps leg over B of `p_term`: the expected ticks before the first
    crash or fault are at most the declared bound. -/
theorem k3m1_pTerm_expectedB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_term h) {A : AdversaryB}
    (hvalid : A.Valid (M.execsB p_term h) (M.decl p_term) (M.initDom p_term))
    {c b : Nat} (hb : (M.decl p_term).expected c = some b) (k : Nat) :
    expB (M.decl p_term) (M.initDom p_term) A
      (fun hh => ((lastExec (M.initDom p_term) (beforeHwB hh)).actsOf c : ℚ)) k ≤ b := by
  have hexp := pTerm_declB.2.2.2.2.2.2.2.2.2.1
  have hc0 : c = 0 := by
    by_contra hc
    have hb' : (Decl.ofText p_term).expected c = some b := hb
    have h1 := hexp c
    have hne : ¬ ((0 : Nat) = c) := fun hh => hc hh.symm
    simp only [hne, ↓reduceIte] at h1
    rw [h1] at hb'
    cases hb'
  subst hc0
  have hb1000 : b = 1000 := by
    have hb' : (Decl.ofText p_term).expected 0 = some b := hb
    have h1 := hexp 0
    simp only [↓reduceIte] at h1
    rw [h1] at hb'
    exact (Option.some.inj hb').symm
  subst hb1000
  have h65 : expB (M.decl p_term) (M.initDom p_term) A
      (fun hh => ((lastExec (M.initDom p_term) (beforeHwB hh)).actsOf 0 : ℚ)) k ≤ 65 := by
    apply expB_le_of_reached (B := 65) (by positivity)
    intro hh hr
    exact Nat.cast_le.mpr (pTerm_beforeHwB_actsOf_le hE hrows hvalid hr)
  exact h65.trans (Nat.cast_le.mpr (Nat.le_add_right 65 935))

/-- The random weights of `p_term` are positive. -/
theorem k3m1_pTerm_probWeightsB {M : CodeModel} :
    ∀ q ws, (M.decl p_term).random q = ws → ws ≠ [] → 0 < ws.sum := by
  intro q ws hws hne
  have hws' : (Decl.ofText p_term).random q = ws := hws
  have hr := pTerm_random
  by_cases hq : q = 0
  · subst hq
    rw [hr.1] at hws'
    subst hws'
    simp only [List.sum_cons, List.sum_nil]
    omega
  · rw [hr.2 q hq] at hws'
    subst hws'
    exact absurd rfl hne

/-- The ending, privacy and guessing conjuncts of `ProbGuaranteesB` at `p_term` are
    vacuous: `p_term` declares none of them. -/
theorem k3m1_pTerm_probVacuousB {M : CodeModel} :
    (M.decl p_term).ends = [] ∧ (∀ q, (M.decl p_term).privacy q = none) ∧
      (∀ q, (M.decl p_term).guess q = none) :=
  ⟨pTerm_declB.2.2.2.2.2.2.2.1, pTerm_declB.2.2.2.2.2.2.2.2.2.2.1,
    pTerm_declB.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Depth zero of the ending bound with `n = 0` and quota `1`: the probability that
    context `0` has not ended after no step is one, above the bound zero. This is
    the computation behind the `ProbOnly` refuter NV:292 over B. -/
theorem probB_ends_zero_eq_one {E : Execution → Prop} {decl : Decl}
    {dom0 : Ctx → Nat} {A : AdversaryB} :
    probB decl dom0 A (fun hh => StepsWithoutEndB E decl.outside dom0 0 0
      (beforeHwB hh)) 0 = 1 := by
  classical
  have hstep : StepsWithoutEndB E decl.outside dom0 0 0 (beforeHwB ([] : List Execution)) := by
    refine ⟨Or.inl (Nat.zero_le _), ?_⟩
    intro i shp hi
    simp only [beforeHwB, List.takeWhile_nil, lastExec, List.getLast?_nil,
      Option.getD_none, Execution.ofList, List.getElem?_nil] at hi
    cases hi
  show (if StepsWithoutEndB E decl.outside dom0 0 0 (beforeHwB ([] : List Execution))
      then (1 : ℚ) else 0) = 1
  rw [if_pos hstep]

end Gabbro.Core.Goal.M1.ProbB
