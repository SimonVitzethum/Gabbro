module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSegMain
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsRecvs
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsGuarantees
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The draw case of the ending bound at `p_ends`: the two draws average to
  the phase bound.
-/

open Classical in
/-- The draw step of the expectation bound at `p_ends`. -/
theorem ends_expOf_le_draw {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hf : hw.faults = false) (hc : hw.cpuFaults = false) {A : Adversary}
    (hValid : A.ValidF true (M.code p_ends) (M.decl p_ends) hw (M.init p_ends))
    (hOnce : A.OncePerAskF true (M.decl p_ends) (M.init p_ends)) {k : Nat}
    (ih : ∀ (h : List Choice), ReachedF true (M.decl p_ends) (M.init p_ends) A h →
      expOf (M.decl p_ends) (M.init p_ends) A
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k h ≤
        endsBh hw (M.init p_ends) h)
    {h : List Choice} (hr : ReachedF true (M.decl p_ends) (M.init p_ends) A h)
    (hby : ¬ ∃ ch ∈ h, ch.byHardware) {c : Ctx} {m : Msg}
    (hA1 : (A h).1 = some (.env (.recv c m))) (hmq : m.qid = 0)
    (hrnd : randomDraw (M.decl p_ends) (A h).1 = some (c, m, [1, 1])) (d : Nat)
    (hd : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) d) :
    expOf (M.decl p_ends) (M.init p_ends) A
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) (k + 1) h ≤
      endsBh hw (M.init p_ends) h := by
  have hValid' : A.ValidF true (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) := by
    rw [ends_code_eq hE] at hValid
    exact hValid
  have hnone : ∀ ch ∈ h, ¬ ch.byHardware := fun ch hch hchby => hby ⟨ch, hch, hchby⟩
  have hseg0 : beforeHw h = h := beforeHw_eq_of_none hnone
  have hsegAll := ends_segInv hE hf hc hValid hOnce hr
  obtain ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
    hendMem, hnoPre, hasksLe, hrecvsLe⟩ := hsegAll
  rw [hseg0] at hinv0 hpc2acts hpc3acts hpc4acts hpc5acts hpc6actsF hpc6actsT hpc2new hendMem hnoPre hasksLe hrecvsLe
  have hinv0' : InvEnds (lastState (M.init p_ends) h) := hinv0
  have hBh0 : endsBh hw (M.init p_ends) h = endsB (lastState (M.init p_ends) h) := by
    simp only [endsBh, if_neg hby, hseg0]
  rw [hBh0]
  have hrndMap : (randomDraw (Decl.ofText p_ends) (A h).1).map (fun r => r.2.2) =
      some [1, 1] := by
    simp only [hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte, Option.map_some,
      show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1]]
  have hchEq : ∀ dd : Nat, withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h) (A h) dd =
      recvChoice (lastState (M.init p_ends) h) c { m with payload := dd } := by
    intro dd
    simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte,
      show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1], recvChoice]
  have hstep0 := hValid' h d hr hd
  have hrndD : randomDraw (Decl.ofText p_ends) (A h).1 = some (c, m, [1, 1]) := hrnd
  simp only [expOf, expOfG, CodeModel.decl, hrndD, Option.map_some] at ⊢
  rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hchEq d] at hstep0
  simp only [hchEq] at ⊢
  have hc0 : c = 0 := by
    rcases hstep0 with hCStep | ⟨hve1, hve2⟩
    · cases hCStep with
      | env hout =>
        exact started_eq_zero_core hinv0.1 hout.1
    · simp only [recvChoice] at hve1
      cases hve1
  subst hc0
  have hendOfPc3 : ((lastState (M.init p_ends) h).ctl 0).pc = 7 →
      (lastState (M.init p_ends) h).ref.ended 0 = false := by
    intro h3
    rcases hinv0'.2.2.2.2.2 with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
      ⟨hpc, -, -, -, -⟩
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact hend
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact absurd (hpc.symm.trans h3) (by omega)
    · exact absurd (hpc.symm.trans h3) (by omega)
  have hBh : ∀ dd : Nat, dd < 2 →
      endsBh hw (M.init p_ends)
        (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }]) =
      (if ((lastState (M.init p_ends) h).ctl 0).pc = 7 then (dd : ℚ)
        else endsB (lastState (M.init p_ends) h)) := by
    intro dd hdd
    have hnot : ¬ ∃ ch ∈ h ++ [recvChoice (lastState (M.init p_ends) h) 0
        { m with payload := dd }], ch.byHardware := by
      intro hcon
      obtain ⟨ch', hmem, hchby⟩ := hcon
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hnone ch' hmem hchby
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [recvChoice, Choice.byHardware, Bool.false_eq_true] at hchby
    have happend : beforeHw (h ++ [recvChoice (lastState (M.init p_ends) h) 0
        { m with payload := dd }]) =
        h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }] := by
      have hnb : ¬ Choice.byHardware
          (recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }) := by
        simp only [recvChoice, Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
      rw [beforeHw_append_of_none hnone hnb, hseg0]
    have hlast : lastState (M.init p_ends)
        (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }]) =
        (recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }).2 := by
      simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.map_some, Option.getD_some]
    have hendEq : (recvChoice (lastState (M.init p_ends) h) 0
        { m with payload := dd }).2.ref.ended 0 =
        (lastState (M.init p_ends) h).ref.ended 0 := rfl
    have hpcEq : ((recvChoice (lastState (M.init p_ends) h) 0
        { m with payload := dd }).2.ctl 0).pc =
        ((lastState (M.init p_ends) h).ctl 0).pc := rfl
    have hmsgEq : ((recvChoice (lastState (M.init p_ends) h) 0
        { m with payload := dd }).2.ctl 0).msg 1 =
        ((lastState (M.init p_ends) h).ctl 0).msg 1 := rfl
    have hregEq : ((recvChoice (lastState (M.init p_ends) h) 0
        { m with payload := dd }).2.ctl 0).reg 2 =
        ((lastState (M.init p_ends) h).ctl 0).reg 2 := rfl
    have hnewestEq : newestReceived
        (recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }).2.ref 0 0 =
        some { m with payload := dd } := by
      have h1 := newestReceived_recv (s := (lastState (M.init p_ends) h).ref) (c := 0)
        (m := { m with payload := dd })
      have hidx : ({ m with payload := dd } : Msg).qid = 0 := hmq
      exact hidx ▸ h1
    by_cases hpc3 : ((lastState (M.init p_ends) h).ctl 0).pc = 7
    · simp only [hpc3, if_true, endsBh, if_neg hnot, happend, hlast, endsB, hendEq, hpcEq,
        hnewestEq, hendOfPc3 hpc3, show ¬((7 : Nat) = 6) by omega, ↓reduceIte,
        Bool.false_eq_true, Nat.cast_zero, Nat.cast_one]
      interval_cases dd <;> simp only [show ¬((1 : Nat) = 0) by omega, ↓reduceIte,
        Bool.false_eq_true, Nat.cast_zero, Nat.cast_one]
    · simp only [hpc3, if_false, endsBh, if_neg hnot, happend, hlast, endsB, hendEq, hpcEq,
        hmsgEq, hregEq, ↓reduceIte, Bool.false_eq_true]
  have hrnext_d : ∀ dd : Nat, dd < 2 →
      ReachedF true (M.decl p_ends) (M.init p_ends) A
        (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }]) := by
    intro dd hdd
    have hd_d : Drawable ((randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2)) dd := by
      intro ws' hw'
      simp only [CodeModel.decl, hrndMap, Option.some.injEq] at hw'
      subst hw'
      interval_cases dd <;> exact ⟨by omega, Nat.zero_lt_one⟩
    have hst : ReachedF true (M.decl p_ends) (M.init p_ends) A
        (h ++ [match (randomDraw (M.decl p_ends) (A h).1).map (fun r => r.2.2) with
          | some _ => withDraw (M.decl p_ends) (lastState (M.init p_ends) h) (A h) dd
          | none => A h]) :=
      ReachedG.step dd hd_d hr
    simp only [CodeModel.decl, hrndMap, hchEq dd] at hst
    exact hst
  have hphase0 := hinv0'.2.2.2.2.2
  rcases hphase0 with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hendPred, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩
  · -- pc `2`: both draws give `1/2`
    have hBhpc : ∀ dd : Nat, dd < 2 →
        endsBh hw (M.init p_ends)
          (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }]) =
        endsB (lastState (M.init p_ends) h) := by
      intro dd hdd
      rw [hBh dd hdd, if_neg (by rw [hpc]; omega)]
    refine le_trans (sum_le_sum_rat _ (g := fun dd =>
      ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ)) *
        endsB (lastState (M.init p_ends) h)) ?_) ?_
    · intro dd hdmem
      have hdd : dd < 2 := List.mem_range.mp hdmem
      exact mul_le_mul_of_nonneg_left (le_trans (ih _ (hrnext_d dd hdd))
        (le_of_eq (hBhpc dd hdd))) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · have hcoeff : ((List.range [1, 1].length).map fun dd =>
          ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ))).sum = 1 := by
        rw [sum_draw_coeff]
        exact div_self (by
          simp only [show ([1, 1] : List Nat).sum = 2 from rfl]
          norm_num)
      rw [sum_map_mul_const, hcoeff, one_mul]
  · -- pc `7`: the draws give `0` and `1`, average `1/2`
    have hBh0 : endsBh hw (M.init p_ends)
        (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := 0 }]) = 0 := by
      have h1 := hBh 0 (by omega)
      rwa [if_pos hpc] at h1
    have hBh1 : endsBh hw (M.init p_ends)
        (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := 1 }]) = 1 := by
      have h1 := hBh 1 (by omega)
      rwa [if_pos hpc] at h1
    have hsum : ((List.range [1, 1].length).map fun dd =>
          ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ)) *
            expOf (M.decl p_ends) (M.init p_ends) A
              (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k
              (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }])).sum ≤
        1 / 2 := by
      have hc0 : (([1, 1].getD 0 0 : ℕ) : ℚ) = 1 := rfl
      have hc1 : (([1, 1].getD 1 0 : ℕ) : ℚ) = 1 := rfl
      calc ((List.range [1, 1].length).map fun dd =>
              ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ)) *
                expOf (M.decl p_ends) (M.init p_ends) A
                  (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
                    (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) k
                  (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }])).sum
          ≤ ((List.range [1, 1].length).map fun dd =>
              ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ)) *
                (dd : ℚ)).sum := by
            apply sum_le_sum_rat
            intro dd hdmem
            have hdd : dd < 2 := List.mem_range.mp hdmem
            have hBhd : endsBh hw (M.init p_ends)
                (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }]) =
                (dd : ℚ) := by
              have h1 := hBh dd hdd
              rwa [if_pos hpc] at h1
            exact mul_le_mul_of_nonneg_left (le_trans (ih _ (hrnext_d dd hdd))
              (le_of_eq hBhd)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = 1 / 2 := by
            simp only [show ([1, 1] : List Nat).length = 2 from rfl,
              show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, hc0, hc1]
            norm_num
    cases hnew : newestReceived (lastState (M.init p_ends) h).ref 0 0 with
    | none =>
      have hBeq : endsB (lastState (M.init p_ends) h) = 1 / 2 := by
        have hend0 : (lastState (M.init p_ends) h).ref.ended 0 = false :=
          hendPred
        simp only [endsB, hend0, hpc, hnew, show ¬((7 : Nat) = 6) by omega, ↓reduceIte,
          Bool.false_eq_true]
      rw [hBeq]
      exact hsum
    | some m0 =>
      by_cases hp0 : m0.payload = 0
      · have hcontra : False := by
          have hrecvsEq := recvsBy_beforeHw_eq hE hf hc hValid hOnce hr
          rw [hseg0] at hrecvsEq
          have hmem : (0, m0) ∈ (lastState (M.init p_ends) h).ref.received :=
            (newestReceived_some_mem hnew).1
          have hmq0 : m0.qid = 0 := (newestReceived_some_mem hnew).2
          have hmemF : (0, m0) ∈ (lastState (M.init p_ends) h).ref.received.filter
              (fun p => p.2.qid == 0) := by
            apply List.mem_filter.mpr
            exact ⟨hmem, by
              show (m0.qid == 0) = true
              rw [hmq0]
              rfl⟩
          have hpos : 0 < ((lastState (M.init p_ends) h).ref.received.filter
              (fun p => p.2.qid == 0)).length := List.length_pos_of_mem hmemF
          have hrndEq : randomDraw (Decl.ofText p_ends) (A h).1 = some (0, m, [1, 1]) := by
            simp only [hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte,
              show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1]]
          have hlt := hOnce h 0 m [1, 1] hr hrndEq
          rw [hmq] at hlt
          omega
        exact hcontra.elim
      · have hBeq : endsB (lastState (M.init p_ends) h) = 1 := by
          have hend0 : (lastState (M.init p_ends) h).ref.ended 0 = false :=
            hendPred
          simp only [endsB, hend0, hpc, hnew, hp0, show ¬((7 : Nat) = 6) by omega,
            ↓reduceIte, Bool.false_eq_true]
        rw [hBeq]
        exact le_trans hsum (by norm_num)
  -- pc `4`, `5`, `6`, `7`, `8`, `9`: draw does not change the bound
  all_goals
    have hBhpc : ∀ dd : Nat, dd < 2 →
        endsBh hw (M.init p_ends)
          (h ++ [recvChoice (lastState (M.init p_ends) h) 0 { m with payload := dd }]) =
        endsB (lastState (M.init p_ends) h) := by
      intro dd hdd
      rw [hBh dd hdd, if_neg (by rw [hpc]; omega)]
    refine le_trans (sum_le_sum_rat _ (g := fun dd =>
      ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ)) *
        endsB (lastState (M.init p_ends) h)) ?_) ?_
    · intro dd hdmem
      have hdd : dd < 2 := List.mem_range.mp hdmem
      exact mul_le_mul_of_nonneg_left (le_trans (ih _ (hrnext_d dd hdd))
        (le_of_eq (hBhpc dd hdd))) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · have hcoeff : ((List.range [1, 1].length).map fun dd =>
          ((([1, 1].getD dd 0 : ℕ) : ℚ) / (([1, 1].sum : ℕ) : ℚ))).sum = 1 := by
        rw [sum_draw_coeff]
        exact div_self (by
          simp only [show ([1, 1] : List Nat).sum = 2 from rfl]
          norm_num)
      rw [sum_map_mul_const, hcoeff, one_mul]



end Gabbro.Core.Goal.M1
