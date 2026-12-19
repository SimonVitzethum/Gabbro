module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsRecvs
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsGuarantees
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsBoundStep
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsBoundDraw
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The ending bound of `p_ends` over machine A: the expectation of not ending
  within `100` steps is at most the phase bound, by induction on the remaining
  steps, and the declared bound `1/2` at the start state.
-/


open Classical in
/-- The expectation of not ending within `100` steps at `p_ends` is at most
    the bound along the history, for every valid adversary that answers each
    ask at most once. -/
theorem ends_expOf_le {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hf : hw.faults = false) (hc : hw.cpuFaults = false) {A : Adversary}
    (hValid : A.ValidF true (M.code p_ends) (M.decl p_ends) hw (M.init p_ends))
    (hOnce : A.OncePerAskF true (M.decl p_ends) (M.init p_ends)) :
    ∀ (k : Nat) (h : List Choice), ReachedF true (M.decl p_ends) (M.init p_ends) A h →
      expOf (M.decl p_ends) (M.init p_ends) A
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k h ≤
        endsBh hw (M.init p_ends) h := by
  have hValid' : A.ValidF true (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) := by
    rw [ends_code_eq hE] at hValid
    exact hValid
  intro k
  induction k with
  | zero =>
    intro h hr
    have hseg := ends_segInv hE hf hc hValid hOnce hr
    show (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) 0
        100 (beforeHw h) then (1 : ℚ) else 0) ≤ endsBh hw (M.init p_ends) h
    by_cases hby : ∃ ch ∈ h, ch.byHardware
    · simp only [endsBh, if_pos hby]
      exact le_rfl
    · have hnone : ∀ ch ∈ h, ¬ ch.byHardware := fun ch hch hchby => hby ⟨ch, hch, hchby⟩
      have hseg0 : beforeHw h = h := beforeHw_eq_of_none hnone
      simp only [endsBh, if_neg hby]
      exact endsB_ind_le hf hc hseg
  | succ k ih =>
    intro h hr
    have hsegAll := ends_segInv hE hf hc hValid hOnce hr
    have hsegH0 := hsegAll
    obtain ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
      hendMem, hnoPre, hasksLe, hrecvsLe⟩ := hsegAll
    by_cases hby : ∃ ch ∈ h, ch.byHardware
    · -- already past a hardware choice: the bound is the segment indicator
      have hBhEq : ∀ ch : Choice, endsBh hw (M.init p_ends) (h ++ [ch]) =
          (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) 0
            100 (beforeHw h) then (1 : ℚ) else 0) := by
        intro ch
        have hby2 := hby
        obtain ⟨ch0, hch0mem, hch0by⟩ := hby2
        simp only [endsBh, if_pos (show ∃ ch' ∈ h ++ [ch], ch'.byHardware from
          ⟨ch0, List.mem_append_left _ hch0mem, hch0by⟩), beforeHw_append_of_byHw_mem ⟨ch0, hch0mem, hch0by⟩]
      have hBh0 : endsBh hw (M.init p_ends) h =
          (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) 0
            100 (beforeHw h) then (1 : ℚ) else 0) := by
        simp only [endsBh, if_pos hby]
      rw [hBh0]
      cases hrnd : randomDraw (Decl.ofText p_ends) (A h).1 with
      | none =>
        have hrnext : ReachedF true (M.decl p_ends) (M.init p_ends) A (h ++ [A h]) := by
          have hd0 : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) 0 := by
            intro ws hw'
            simp only [CodeModel.decl, hrnd, Option.map_none] at hw'
            cases hw'
          have hst := ReachedG.step 0 hd0 hr
          simp only [CodeModel.decl, Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd, Option.map_none, Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw] at hst
          exact hst
        have hexp : expOf (M.decl p_ends) (M.init p_ends) A
            (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
              (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) (k + 1) h =
            expOf (M.decl p_ends) (M.init p_ends) A
              (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k (h ++ [A h]) := by
          simp only [expOf, expOfG, CodeModel.decl, hrnd, Option.map_none]
        rw [hexp]
        exact le_trans (ih _ hrnext) (le_of_eq (hBhEq (A h)))
      | some x =>
        obtain ⟨c, m, ws⟩ := x
        have hform : (A h).1 = some (.env (.recv c m)) ∧ m.qid = 0 ∧ ws = [1, 1] := by
          cases h1 : (A h).1 with
          | none =>
            rw [h1] at hrnd
            cases hrnd
          | some ev =>
            cases ev with
            | env r =>
              cases r with
              | recv c' m' =>
                simp only [h1, randomDraw] at hrnd
                by_cases hrw : (Decl.ofText p_ends).random m'.qid = []
                · rw [if_pos hrw] at hrnd
                  cases hrnd
                · rw [if_neg hrw] at hrnd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrnd
                  obtain ⟨rfl, rfl, hrw2⟩ := hrnd
                  have hmq : m'.qid = 0 := by
                    by_contra hq
                    have hrl : (Decl.ofText p_ends).random m'.qid = [] := by
                      rw [ends_decl_random_cases, if_neg hq]
                    exact hrw hrl
                  refine ⟨rfl, hmq, ?_⟩
                  rw [← hrw2, hmq, ends_decl_random_cases]
                  simp only [if_true]
              | _ =>
                simp only [h1, randomDraw] at hrnd
                cases hrnd
            | act c' r vv d' cell w rd =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | spec c' pc n cell w sc ds =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | noise cell w =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | glitch c' pc r' v cap =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
        obtain ⟨hA1, hmq, hws⟩ := hform
        have hrndMap : (randomDraw (Decl.ofText p_ends) (A h).1).map (fun r => r.2.2) =
            some [1, 1] := by
          simp only [hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte, Option.map_some,
            show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1]]
        have hexp : expOf (M.decl p_ends) (M.init p_ends) A
            (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
              (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) (k + 1) h =
            ((List.range [1, 1].length).map fun d =>
              (((([1, 1].getD d 0 : ℕ) : ℚ)) / ((([1, 1].sum : ℕ) : ℚ))) *
                expOf (M.decl p_ends) (M.init p_ends) A
                  (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                    (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k
                  (h ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h) (A h) d])).sum := by
          simp only [expOf, expOfG, CodeModel.decl, hrndMap, hws]
        rw [hexp]
        have hterm : ∀ d ∈ List.range [1, 1].length,
            (((([1, 1].getD d 0 : ℕ) : ℚ)) / ((([1, 1].sum : ℕ) : ℚ))) *
              expOf (M.decl p_ends) (M.init p_ends) A
                (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                  (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k
                (h ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h) (A h) d]) ≤
            (((([1, 1].getD d 0 : ℕ) : ℚ)) / ((([1, 1].sum : ℕ) : ℚ))) *
              (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends)
                0 100 (beforeHw h) then (1 : ℚ) else 0) := by
          intro d hdmem
          have hdlt : d < 2 := List.mem_range.mp hdmem
          have hd_d : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) d := by
            intro ws' hw'
            simp only [CodeModel.decl, hrndMap, Option.some.injEq] at hw'
            subst hw'
            interval_cases d <;> exact ⟨by omega, Nat.zero_lt_one⟩
          have hrnext : ReachedF true (M.decl p_ends) (M.init p_ends) A
              (h ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h) (A h) d]) := by
            have hst := ReachedG.step d hd_d hr
            simp only [CodeModel.decl, Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrndMap, Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true] at hst
            exact hst
          exact mul_le_mul_of_nonneg_left (le_trans (ih _ hrnext) (le_of_eq (hBhEq _)))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        calc ((List.range [1, 1].length).map fun d =>
                (((([1, 1].getD d 0 : ℕ) : ℚ)) / ((([1, 1].sum : ℕ) : ℚ))) *
                  expOf (M.decl p_ends) (M.init p_ends) A
                    (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                      (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k
                    (h ++ [withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h) (A h) d])).sum
            ≤ ((List.range [1, 1].length).map fun d =>
                (((([1, 1].getD d 0 : ℕ) : ℚ)) / ((([1, 1].sum : ℕ) : ℚ))) *
                  (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                    (M.init p_ends) 0 100 (beforeHw h) then (1 : ℚ) else 0)).sum :=
              sum_le_sum_rat _ hterm
          _ = (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                (M.init p_ends) 0 100 (beforeHw h) then (1 : ℚ) else 0) := by
              rw [sum_map_mul_const, sum_draw_coeff]
              norm_num
    · -- no hardware choice yet: the phase bound
      have hnone : ∀ ch ∈ h, ¬ ch.byHardware := fun ch hch hchby => hby ⟨ch, hch, hchby⟩
      have hseg0 : beforeHw h = h := beforeHw_eq_of_none hnone
      rw [hseg0] at hinv0 hpc2acts hpc3acts hpc4acts hpc5acts hpc6actsF hpc6actsT hpc2new hendMem hnoPre hasksLe hrecvsLe
      have hinv0' : InvEnds (lastState (M.init p_ends) h) := hinv0
      have hBh0 : endsBh hw (M.init p_ends) h = endsB (lastState (M.init p_ends) h) := by
        simp only [endsBh, if_neg hby, hseg0]
      rw [hBh0]
      cases hrnd : randomDraw (Decl.ofText p_ends) (A h).1 with
      | none =>
        have hd0 : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) 0 := by
          intro ws hw'
          simp only [CodeModel.decl, hrnd, Option.map_none] at hw'
          cases hw'
        have hstep0 := hValid' h 0 hr hd0
        have hwd : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h) (A h) 0 = A h := by
          simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, hrnd]
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd] at hstep0
        have hexp : expOf (M.decl p_ends) (M.init p_ends) A
            (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
              (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) (k + 1) h =
            expOf (M.decl p_ends) (M.init p_ends) A
              (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k (h ++ [A h]) := by
          simp only [expOf, expOfG, CodeModel.decl, hrnd, Option.map_none]
        rw [hexp]
        have hrnext : ReachedF true (M.decl p_ends) (M.init p_ends) A (h ++ [A h]) := by
          have hd0 : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) 0 := by
            intro ws hw'
            simp only [CodeModel.decl, hrnd, Option.map_none] at hw'
            cases hw'
          have hst := ReachedG.step 0 hd0 hr
          simp only [CodeModel.decl, Gabbro.Core.Goal.M1.ProbFresh.rndF_true, hrnd, Option.map_none, Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw] at hst
          exact hst
        by_cases hbych : (A h).byHardware
        · have hBhNext : endsBh hw (M.init p_ends) (h ++ [A h]) =
              (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends)
                0 100 h then (1 : ℚ) else 0) := by
            have hmem : ∃ ch ∈ h ++ [A h], ch.byHardware :=
              ⟨A h, List.mem_append_right _ (List.mem_singleton_self _), hbych⟩
            simp only [endsBh, if_pos hmem, beforeHw_append_of_byHw_choice hnone hbych, hseg0]
          refine le_trans (ih _ hrnext) ?_
          rw [hBhNext]
          have hle := endsB_ind_le hf hc hsegH0
          rwa [hseg0] at hle
        · have hBhNext : endsBh hw (M.init p_ends) (h ++ [A h]) =
              endsB (lastState (M.init p_ends) (h ++ [A h])) := by
            have hnot : ¬ ∃ ch ∈ h ++ [A h], ch.byHardware := by
              intro hcon
              obtain ⟨ch', hmem, hchby⟩ := hcon
              rcases List.mem_append.mp hmem with hmem | hmem
              · exact hnone ch' hmem hchby
              · simp only [List.mem_singleton] at hmem
                subst hmem
                exact hbych hchby
            simp only [endsBh, if_neg hnot, beforeHw_append_of_none hnone hbych, hseg0]
          refine le_trans (ih _ hrnext) ?_
          rw [hBhNext]
          have hlast : lastState (M.init p_ends) (h ++ [A h]) = (A h).2 := by
            simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.map_some, Option.getD_some]
          rw [hlast]
          exact endsB_le_of_step_nondraw hf hc hinv0 (fun hpc => (hpc2new hpc).1) hstep0 hrnd hbych
      | some x =>
        obtain ⟨c, m, ws⟩ := x
        have hform : (A h).1 = some (.env (.recv c m)) ∧ m.qid = 0 ∧ ws = [1, 1] := by
          cases h1 : (A h).1 with
          | none =>
            rw [h1] at hrnd
            cases hrnd
          | some ev =>
            cases ev with
            | env r =>
              cases r with
              | recv c' m' =>
                simp only [h1, randomDraw] at hrnd
                by_cases hrw : (Decl.ofText p_ends).random m'.qid = []
                · rw [if_pos hrw] at hrnd
                  cases hrnd
                · rw [if_neg hrw] at hrnd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrnd
                  obtain ⟨rfl, rfl, hrw2⟩ := hrnd
                  have hmq : m'.qid = 0 := by
                    by_contra hq
                    have hrl : (Decl.ofText p_ends).random m'.qid = [] := by
                      rw [ends_decl_random_cases, if_neg hq]
                    exact hrw hrl
                  refine ⟨rfl, hmq, ?_⟩
                  rw [← hrw2, hmq, ends_decl_random_cases]
                  simp only [if_true]
              | _ =>
                simp only [h1, randomDraw] at hrnd
                cases hrnd
            | act c' r vv d' cell w rd =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | spec c' pc n cell w sc ds =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | noise cell w =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | glitch c' pc r' v cap =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
        obtain ⟨hA1, hmq, hws⟩ := hform
        have hrndM : randomDraw (M.decl p_ends) (A h).1 = some (c, m, [1, 1]) := by
          rw [← hws]
          exact hrnd
        have hd0 : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) 0 := by
          intro ws' hw'
          simp only [hrndM, Option.map_some, Option.some.injEq] at hw'
          subst hw'
          exact ⟨Nat.zero_lt_two, Nat.zero_lt_one⟩
        have hdraw := ends_expOf_le_draw hE hf hc hValid hOnce ih hr hby hA1 hmq hrndM 0 hd0
        rwa [hBh0] at hdraw
open Classical in
/-- The probabilistic guarantees of `p_ends`. -/
theorem k3m1_ends_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) (ℓ : Nat) :
    ProbGuarantees (M.code p_ends) (M.decl p_ends) h (M.init p_ends) ℓ := by
  obtain ⟨hf, hc⟩ := ends_rowsHold_faultfree hE hrows
  have hcode : M.code p_ends = elaborateText p_ends := ends_code_eq hE
  have hdecl : M.decl p_ends = Decl.ofText p_ends := rfl
  rw [hcode, hdecl]
  refine ⟨?_, fun A hValid hOnce => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q ws hq hne
    rw [ends_decl_random_cases] at hq
    by_cases hq0 : q = 0
    · rw [if_pos hq0] at hq
      subst hq
      exact Nat.succ_pos _
    · rw [if_neg hq0] at hq
      exact absurd hq.symm hne
  · intro c n p r hmem k
    obtain ⟨rfl, rfl, rfl, rfl⟩ : c = 0 ∧ n = 100 ∧ p = 1 ∧ r = 2 := by
      have hends := pEnds_decl.1
      rw [hends] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem
    have hBhInit : endsBh h (M.init p_ends) [] = 1 / 2 := by
      have hinv0 := invEnds_init hE
      have hpc0 : ((M.init p_ends).ctl 0).pc = 6 := by
        have h1 : (M.init p_ends).ctl 0 = Ctl.init (elaborateText p_ends) 0 := by
          simp only [CodeModel.init, ends_code_eq hE, codeInit]
        rw [h1]
        show (Ctl.init (elaborateText p_ends) 0).pc = 6
        simp only [Ctl.init, ends_entry_elab]
      have hend0 : (M.init p_ends).ref.ended 0 = false := by
        obtain ⟨-, -, -, -, -, hphase0⟩ := hinv0
        rcases hphase0 with ⟨-, -, -, hend0, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
          ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend0, -⟩
        · exact hend0
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
        · exact absurd (hpc0.symm.trans hpc) (by omega)
      change endsBh h (M.init p_ends) [] = 1 / 2
      simp only [endsBh, List.not_mem_nil, false_and, exists_false, ↓reduceIte, beforeHw, List.takeWhile_nil,
        lastState, List.getLast?_nil, Option.map_none, Option.getD_none, endsB, hend0, hpc0,
        Bool.false_eq_true]
    have h17 : h.freshRandom = true := hrows.1 17 (by
      rw [ends_rowsOf hE]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hValidM : A.ValidF true (M.code p_ends) (M.decl p_ends) h (M.init p_ends) := by
      rw [h17] at hValid
      rw [hcode, hdecl]
      exact hValid
    have hOnceM : A.OncePerAskF true (M.decl p_ends) (M.init p_ends) := by
      rw [hdecl]
      have h17 : h.freshRandom = true := hrows.1 17 (by
        rw [ends_rowsOf hE]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      rw [h17] at hOnce
      exact hOnce rfl
    have hle := ends_expOf_le hE hf hc hValidM hOnceM k [] ReachedG.nil
    rw [h17, Gabbro.Core.Goal.M1.ProbFresh.probOfF_true]
    exact le_trans (le_trans hle (le_of_eq hBhInit)) (by norm_num)
  · intro c ht
    have h1 := ends_decl_rest.1 c
    rw [h1] at ht
    cases ht
  · intro c b hb
    have h1 := ends_decl_rest.2.1 c
    rw [h1] at hb
    cases hb
  · intro q p r A' hpriv
    have h1 := ends_decl_rest.2.2.1 q
    rw [h1] at hpriv
    cases hpriv
  · intro q p r b hguess
    have h1 := ends_decl_rest.2.2.2.1 q
    rw [h1] at hguess
    cases hguess


end Gabbro.Core.Goal.M1
