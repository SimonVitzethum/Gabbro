module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Ends.EndsIter

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The probability of not ending within `100` steps at `p_ends` under the
  target adversary is `1/2`: the first step is the ask, the second draws
  the fair coin, payload `0` walks to the stop, and payload `1` walks into
  the long loop past `100` acting steps. Hence NV:353 over A.
-/

/-- One expectation step at a draw-free choice. -/
theorem expOf_succ_none {decl : Decl} {u0 : CSys} {A : Adversary}
    {f : List Choice → ℚ} {n : Nat} {h : List Choice}
    (hrnd : ((randomDraw decl (A h).1).map (fun r => r.2.2)) = none) :
    expOf decl u0 A f (n + 1) h = expOf decl u0 A f n (h ++ [A h]) := by
  simp only [expOf, expOfG, hrnd, Option.map_none]

/-- One expectation step at a drawn choice. -/
theorem expOf_succ_some {decl : Decl} {u0 : CSys} {A : Adversary}
    {f : List Choice → ℚ} {n : Nat} {h : List Choice} {ws : List Nat}
    (hrnd : ((randomDraw decl (A h).1).map (fun r => r.2.2)) = some ws) :
    expOf decl u0 A f (n + 1) h =
      ((List.range ws.length).map fun d =>
        ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
          expOf decl u0 A f n (h ++ [withDraw decl (lastState u0 h) (A h) d])).sum := by
  simp only [expOf, expOfG, hrnd]

open Classical in
/-- The indicator of not ending within `100` steps at `p_ends` is `1` after
    `110` further steps on the long path. -/
theorem ends_f_iterHist1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0)
      (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110) = 1 := by
  have hiter := ends_iterHist1 hE hf hc 110 (endsHist1_h2 hE hf hc)
  have hacts1 : actsCount 0 ([endsAdv hw (M.init p_ends) []] ++
      [withDraw (Decl.ofText p_ends)
        (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
        (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) = 1 :=
    (endsAdv_second hE hf hc (show (1 : Nat) < 2 by omega)).2.2.2.2.2.2
  have hW : StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
      (M.init p_ends) 0 100
      (beforeHw (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110)) := by
    refine ⟨Or.inl ?_, ?_⟩
    · have hseg : beforeHw (iterHist (endsAdv hw (M.init p_ends))
          ([endsAdv hw (M.init p_ends) []] ++
            [withDraw (Decl.ofText p_ends)
              (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
              (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110) =
          iterHist (endsAdv hw (M.init p_ends))
            ([endsAdv hw (M.init p_ends) []] ++
              [withDraw (Decl.ofText p_ends)
                (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
                (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110 :=
        hiter.1.2.2.1
      rw [hseg, hiter.2, hacts1]
      omega
    · intro ch hmem vv dd cell w rd
      have hseg : beforeHw (iterHist (endsAdv hw (M.init p_ends))
          ([endsAdv hw (M.init p_ends) []] ++
            [withDraw (Decl.ofText p_ends)
              (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
              (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110) =
          iterHist (endsAdv hw (M.init p_ends))
            ([endsAdv hw (M.init p_ends) []] ++
              [withDraw (Decl.ofText p_ends)
                (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
                (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110 :=
        hiter.1.2.2.1
      rw [hseg] at hmem
      exact hiter.1.2.2.2.2.2.2.2 ch hmem vv dd cell w rd
  show (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
      (M.init p_ends) 0 100
      (beforeHw (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) 110))
      then (1 : ℚ) else 0) = 1
  rw [if_pos hW]

open Classical in
/-- The indicator of not ending within `100` steps at `p_ends` is `0` after
    `110` further steps on the short path. -/
theorem ends_f_iterHist0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0)
      (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) 110) = 0 := by
  have hsecond := endsAdv_second hE hf hc (show (0 : Nat) < 2 by omega)
  have hiter := ends_iterHist0 hE hf hc 110 (endsHist0_h2 hE hf hc)
  have hdist : endsDist0
      (lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0])) = 4 := by
    have hendF : (lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0])).ref.ended 0 =
        false := hsecond.2.2.2.2.1
    have hne : ¬ ((lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0])).ref.ended 0 =
        true) := by
      rw [hendF]
      intro hcon
      cases hcon
    have hpc3 : ((lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0])).ctl 0).pc = 7 :=
      hsecond.2.2.2.1
    simp only [endsDist0, if_neg hne, if_pos hpc3]
  have hdist110 : endsDist0
      (lastState (M.init p_ends)
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0])) ≤ 110 := by
    omega
  obtain ⟨-, ch, hch, vv, dd, cell, w, rd, hform⟩ := hiter.2.2 hdist110
  have hseg : beforeHw (iterHist (endsAdv hw (M.init p_ends))
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) 110) =
      iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) 110 :=
    hiter.1.2.2.1
  have hnW : ¬ StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
      (M.init p_ends) 0 100
      (beforeHw (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) 110)) := by
    intro hW
    have hmem : ch ∈ beforeHw (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) 110) := by
      rw [hseg]; exact hch
    exact hW.2 ch hmem vv dd cell w rd hform
  show (if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
      (M.init p_ends) 0 100
      (beforeHw (iterHist (endsAdv hw (M.init p_ends))
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) 110))
      then (1 : ℚ) else 0) = 0
  rw [if_neg hnW]

open Classical in
/-- The probability under the target adversary at `p_ends` of not ending
    within `100` steps is `1/2` at step `112`. -/
theorem ends_probOf_eq {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    probOf (M.decl p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => StepsWithoutEnd (M.code p_ends) (M.decl p_ends) hw (M.init p_ends)
        0 100 (beforeHw hh)) 112 = 1 / 2 := by
  have hfirst := endsAdv_first hE hf hc
  have hsecond0 := endsAdv_second hE hf hc (show (0 : Nat) < 2 by omega)
  have hsecond1 := endsAdv_second hE hf hc (show (1 : Nat) < 2 by omega)
  have hstepHist1 : ∀ h : List Choice, EndsHist1 (M.init p_ends) h →
      randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) h).1 = none ∧
        EndsHist1 (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) := by
    intro h hP
    have h1 := endsHist1_step hE hf hc hP
    exact ⟨h1.1, h1.2.1⟩
  have hstepHist0 : ∀ h : List Choice, EndsHist0 (M.init p_ends) h →
      randomDraw (Decl.ofText p_ends) (endsAdv hw (M.init p_ends) h).1 = none ∧
        EndsHist0 (M.init p_ends) (h ++ [endsAdv hw (M.init p_ends) h]) := by
    intro h hP
    have h1 := endsHist0_step hE hf hc hP
    exact ⟨h1.1, h1.2.1⟩
  have hE1 : expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 110
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) = 1 := by
    rw [expOf_iterHist_of_noDraw hstepHist1 110 (endsHist1_h2 hE hf hc)]
    exact ends_f_iterHist1 hE hf hc
  have hE0 : expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 110
      ([endsAdv hw (M.init p_ends) []] ++
        [withDraw (Decl.ofText p_ends)
          (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
          (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) = 0 := by
    rw [expOf_iterHist_of_noDraw hstepHist0 110 (endsHist0_h2 hE hf hc)]
    exact ends_f_iterHist0 hE hf hc
  have hmap1 : ((randomDraw (Decl.ofText p_ends)
      ((endsAdv hw (M.init p_ends)) []).1).map (fun r => r.2.2)) = none := by
    rw [hfirst.2.2.2.2.2.2]
    rfl
  have hmap2 : ((randomDraw (Decl.ofText p_ends)
      ((endsAdv hw (M.init p_ends)) [endsAdv hw (M.init p_ends) []]).1).map
      (fun r => r.2.2)) = some [1, 1] := by
    have h1 : randomDraw (Decl.ofText p_ends)
        ((endsAdv hw (M.init p_ends)) [endsAdv hw (M.init p_ends) []]).1 =
        some (0, endsMsg 0, [1, 1]) := by
      rw [hsecond1.1]
      exact ends_randomDraw_recvTemplate
    rw [h1]
    rfl
  have hstep1exp : expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 112 [] =
      expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 111
        [endsAdv hw (M.init p_ends) []] := by
    show expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) (111 + 1) [] =
      expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 111
        ([] ++ [endsAdv hw (M.init p_ends) []])
    exact expOf_succ_none hmap1
  have hc0 : [1, 1].getD 0 0 = 1 := rfl
  have hc1 : [1, 1].getD 1 0 = 1 := rfl
  have hstep2exp : expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 111
      [endsAdv hw (M.init p_ends) []] =
      (1 / 2) * expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 110
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 0]) +
      (1 / 2) * expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 110
        ([endsAdv hw (M.init p_ends) []] ++
          [withDraw (Decl.ofText p_ends)
            (lastState (M.init p_ends) [endsAdv hw (M.init p_ends) []])
            (endsAdv hw (M.init p_ends) [endsAdv hw (M.init p_ends) []]) 1]) := by
    have hrange : List.range [1, 1].length = [0, 1] := rfl
    show expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
        (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
          (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) (110 + 1)
        [endsAdv hw (M.init p_ends) []] = _
    rw [expOf_succ_some hmap2, hrange]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc0, hc1]
    norm_num
  rw [ends_code_eq hE]
  show expOf (Decl.ofText p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => if StepsWithoutEnd (elaborateText p_ends) (Decl.ofText p_ends) hw
        (M.init p_ends) 0 100 (beforeHw hh) then (1 : ℚ) else 0) 112 [] = 1 / 2
  rw [hstep1exp, hstep2exp, hE0, hE1]
  norm_num

/-- NV:353 for `p_ends` over A. -/
theorem k3m1_nv353 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_ends) {hw : Hw} (hrows : M.rowsHold p_ends hw) :
    ∃ p h c n pr r, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧
      (c, n, pr, r) ∈ (M.decl p).ends ∧ 0 < pr ∧ (pr : ℚ) < (r : ℚ) ∧
      A.ValidF true (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAskF true (M.decl p) (M.init p) ∧
      (∃ hs, ReachedF true (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs)) ∧
      ∃ k, 0 < probOf (M.decl p) (M.init p) A
        (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh)) k ∧
        probOf (M.decl p) (M.init p) A
          (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh)) k <
          1 := by
  obtain ⟨hf, hc⟩ := ends_rowsHold_faultfree hE hrows
  have hfirst := endsAdv_first hE hf hc
  have hprob : probOf (M.decl p_ends) (M.init p_ends) (endsAdv hw (M.init p_ends))
      (fun hh => StepsWithoutEnd (M.code p_ends) (M.decl p_ends) hw (M.init p_ends)
        0 100 (beforeHw hh)) 112 = 1 / 2 := ends_probOf_eq hE hf hc
  refine ⟨p_ends, hw, 0, 100, 1, 2, endsAdv hw (M.init p_ends), hacc, hrows, ?_,
    Nat.zero_lt_one, by norm_num, endsAdv_valid hE hf hc, endsAdv_once hE hf hc, ?_,
    112, ?_, ?_⟩
  · show (0, 100, 1, 2) ∈ (Decl.ofText p_ends).ends
    rw [pEnds_decl.1]
    exact List.mem_singleton_self _
  · refine ⟨[endsAdv hw (M.init p_ends) []], ?_, ?_⟩
    · have hrndM : randomDraw (M.decl p_ends) ((endsAdv hw (M.init p_ends)) []).1 =
          none := hfirst.2.2.2.2.2.2
      exact reached_singleton_of_none hrndM
    · have hnb : ¬ (actChoice (elaborateText p_ends) hw (M.init p_ends) 0).byHardware :=
        actChoice_not_byHardware_ends (ends_instr_exists_of_invEnds (invEnds_init hE))
      have hseg : beforeHw [endsAdv hw (M.init p_ends) []] =
          [endsAdv hw (M.init p_ends) []] := by
        rw [hfirst.1]
        exact beforeHw_eq_of_none (by
          intro ch hch
          simp only [List.mem_singleton] at hch
          subst hch
          exact hnb)
      rw [hseg, hfirst.1, hfirst.2.2.2.2.2.1]
      exact Nat.zero_lt_one
  · rw [hprob]
    norm_num
  · rw [hprob]
    norm_num
