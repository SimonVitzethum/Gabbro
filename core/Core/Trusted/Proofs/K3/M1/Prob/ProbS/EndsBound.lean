module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsB
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Decl
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The ending bound of `p_ends` on S (assignment K3-W9): the expectation of not ending
  within `100` steps is at most the bound `endsBoundS` along the history, by induction on the
  remaining steps (before the first answer the bound is `1/2`, the fair draw splits it into
  `0` and `1`; afterwards the bound is constant), and the probabilistic guarantees of
  `p_ends`: the declared ending bound, the other components being vacuous for its header.
-/

/-- `p_ends` declares no terminating context. -/
theorem ends_decl_terminates_false {c : Nat} : (Decl.ofText p_ends).terminates c = false := by
  simp only [p_ends, decl_terminates_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- `p_ends` declares no expected-step bound. -/
theorem ends_decl_expected_none {c : Nat} : (Decl.ofText p_ends).expected c = none := by
  simp only [p_ends, decl_expected_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- `p_ends` declares no private question. -/
theorem ends_decl_privacy_none {q : Nat} : (Decl.ofText p_ends).privacy q = none := by
  simp only [p_ends, decl_privacy_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- `p_ends` declares no guessable question. -/
theorem ends_decl_guess_none {q : Nat} : (Decl.ofText p_ends).guess q = none := by
  simp only [p_ends, decl_guess_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- The first answer after filling a drawn call of thread `k` is the draw, when no crash or
    fault precedes and none was answered before. -/
theorem firstAnswer_beforeHwS_append_fill {M : CodeModel} {os : S.Os} {hw : S.SHw}
    {A : S.SAdversary} {h : List S.SChoice} {k n r : Nat} {args : List Nat}
    {ps : List S.Pending} {t : S.Thread} {d : Nat}
    (hh : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v))
    (hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = none)
    (hA1 : (A h).1 = some (.call k n args r ps))
    (hin : (M.simage p_ends).io.input n args = some 0)
    (htk : (S.lastS os h).threads k = some t) :
    S.firstAnswerS (M.simage p_ends) 0
      (S.beforeHwS (h ++ [S.fillS os hw h (A h) d])) = some d := by
  have hfill1 : (S.fillS os hw h (A h) d).1 = some (.call k n args d ps) := by
    simp only [S.fillS, hA1, htk]
  have hc : (S.fillS os hw h (A h) d).1 ≠ some .crash ∧
      ∀ a v, (S.fillS os hw h (A h) d).1 ≠ some (.fault a v) := by
    rw [hfill1]
    constructor
    · intro hh2
      cases hh2
    · intro a v hh2
      cases hh2
  rw [firstAnswer_beforeHwS_append_of_not_bad hh hc, hfa]
  simp only [Option.none_or, hfill1, hin, ↓reduceIte]

open Classical in
/-- One step of the ending bound of `p_ends` when the pick draws nothing: the bound does not
    change along the pick. -/
theorem ends_expOfG_le_none {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hf : M.srules.forms p_ends = [p_ends]) {A : S.SAdversary} {n : Nat}
    (ih : ∀ h : List S.SChoice, S.ReachedSF (M.simage p_ends) os hw A h →
      Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
        (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
          then (1 : ℚ) else 0) n h ≤ endsBoundS (M := M) h)
    {h : List S.SChoice} (hreach : S.ReachedSF (M.simage p_ends) os hw A h)
    (hdraw : S.drawS (M.simage p_ends) (A h) = none) (hosf : os.freshRandom = true) :
    Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
      (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
        then (1 : ℚ) else 0) (n + 1) h ≤ endsBoundS (M := M) h := by
  have hB_of_fa_eq : ∀ {h' : List S.SChoice},
      S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h') =
        S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) →
      endsBoundS (M := M) h' = endsBoundS (M := M) h := by
    intro h' hh'
    simp only [endsBoundS, hh']
  simp only [expOfG, hdraw]
  have hreach' : S.ReachedSF (M.simage p_ends) os hw A (h ++ [A h]) := by
    have hdf : S.drawSF (M.simage p_ends) os (A h) = none := by
      simpa only [S.drawSF, hosf] using hdraw
    have hs := ReachedG.step 0
      (show Ref.Drawable (S.drawSF (M.simage p_ends) os (A h)) 0 from
        by
          rw [hdf]
          intro ws' hws
          cases hws) hreach
    simp only [hdf] at hs
    exact hs
  refine le_trans (ih _ hreach') (le_of_eq ?_)
  apply hB_of_fa_eq
  cases hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) with
  | none => exact firstAnswer_beforeHwS_append_of_draw_none hf hfa hdraw
  | some v => exact firstAnswer_beforeHwS_append_some hfa

open Classical in
/-- A filled drawn pick of `p_ends` at a reached history is reached. -/
theorem ends_reached_fill {M : CodeModel} {os : S.Os} {hw : S.SHw} {A : S.SAdversary}
    {h : List S.SChoice} (hreach : S.ReachedSF (M.simage p_ends) os hw A h) {d : Nat}
    (hd : d < 2) (hdraw : S.drawS (M.simage p_ends) (A h) = some [1, 1])
    (hosf : os.freshRandom = true) :
    S.ReachedSF (M.simage p_ends) os hw A (h ++ [S.fillSF os hw h (A h) d]) := by
  have hwpos : 0 < ([1, 1] : List Nat).getD d 0 := by
    rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hd) with hd01 | hd01
    · rw [Nat.lt_one_iff.mp hd01]
      exact Nat.succ_pos 0
    · rw [hd01]
      exact Nat.succ_pos 0
  have hd0 : Ref.Drawable (S.drawS (M.simage p_ends) (A h)) d := by
    rw [hdraw]
    exact drawable_of_pos (show d < [1, 1].length from hd) hwpos
  have hs := ReachedG.step d (by simpa only [S.drawSF, hosf] using hd0) hreach
  have hdf : S.drawSF (M.simage p_ends) os (A h) = some [1, 1] := by
    simpa only [S.drawSF, hosf] using hdraw
  simp only [hdf] at hs
  exact hs

/-- A valid adversary's drawn call of `p_ends` acts on an existing thread. -/
theorem ends_threads_of_valid_call {M : CodeModel} {os : S.Os} {hw : S.SHw}
    {A : S.SAdversary} (hvalid : S.ValidSF (M.simage p_ends) os hw A)
    {h : List S.SChoice} (hreach : S.ReachedSF (M.simage p_ends) os hw A h)
    {k n r : Nat} {args : List Nat} {ps : List S.Pending}
    (hA1 : (A h).1 = some (.call k n args r ps))
    (hdraw : S.drawS (M.simage p_ends) (A h) = some [1, 1]) (hosf : os.freshRandom = true) :
    ∃ t, (S.lastS os h).threads k = some t := by
    have hd0 : Ref.Drawable (S.drawS (M.simage p_ends) (A h)) 0 := by
      rw [hdraw]
      exact drawable_of_pos (show 0 < [1, 1].length from Nat.succ_pos 1)
        (Nat.succ_pos 0)
    have hd0F : Ref.Drawable (S.drawSF (M.simage p_ends) os (A h)) 0 := by
      simpa only [S.drawSF, hosf] using hd0
    rcases hvalid.2 h 0 hreach hd0F with ⟨h1, -⟩ | ⟨e, he1, hstep⟩
    · exfalso
      have h1' : (S.fillS os hw h (A h) 0).1 = none := by
        have hh2 := h1
        simp only [S.pickSF, S.drawSF, hosf, hdraw, S.fillSF] at hh2
        exact hh2
      cases ht : (S.lastS os h).threads k with
      | none =>
          have hfill1 : (S.fillS os hw h (A h) 0).1 =
              some (.call k n args 0 ps) := by
            simp only [S.fillS, hA1, ht]
          rw [hfill1] at h1'
          cases h1'
      | some t =>
          have hfill1 : (S.fillS os hw h (A h) 0).1 =
              some (.call k n args 0 ps) := by
            simp only [S.fillS, hA1, ht]
          rw [hfill1] at h1'
          cases h1'
    · cases ht : (S.lastS os h).threads k with
      | some t => exact ⟨t, rfl⟩
      | none =>
          exfalso
          have h2 : S.pickSF (M.simage p_ends) os hw A h 0 =
              (some (.call k n args 0 ps), S.lastS os h) := by
            simp only [S.pickSF, S.drawSF, hosf, hdraw, S.fillSF, S.fillS, hA1, ht]
          obtain ⟨s', hs'⟩ : ∃ s', (S.pickSF (M.simage p_ends) os hw A h 0).2 = s' := ⟨_, rfl⟩
          rw [hs'] at hstep
          rw [h2] at he1
          dsimp only at he1
          have hee : e = .call k n args 0 ps := Option.some.inj he1.symm
          subst hee
          cases hstep with
          | @call _ _ _ _ hth _ _ _ _ _ _ _ _ _ =>
              rw [ht] at hth
              cases hth

/-- The weighted sum of a constant bound along the filled picks of `p_ends`. -/
theorem endsB_sum_const {M : CodeModel} {os : S.Os} {hw : S.SHw} {A : S.SAdversary}
    {h : List S.SChoice} {B : ℚ} (hW : (([1, 1].sum : Nat) : ℚ) ≠ 0)
    (hnext : ∀ d, endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d]) = B)
    (hBh : endsBoundS (M := M) h = B) :
    ((List.range [1, 1].length).map fun d =>
      ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
        endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d])).sum ≤ endsBoundS (M := M) h := by
  have hmap : ((List.range [1, 1].length).map fun d =>
        ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
          endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d])) =
      ((List.range [1, 1].length).map fun d =>
        ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) * B) := by
    apply List.map_congr_left
    intro d _
    rw [hnext d]
  rw [hmap]
  exact le_of_eq ((weighted_sum_const hW B).trans hBh.symm)

/-- The weighted sum of the bound along the filled picks of `p_ends` before the first
    answer, with no crash or fault in the history: it is `1/2`. -/
theorem endsB_sum_none_not_bad {M : CodeModel} {os : S.Os} {hw : S.SHw} {A : S.SAdversary}
    {h : List S.SChoice} {k n r : Nat} {args : List Nat} {ps : List S.Pending}
    {t : S.Thread}
    (hh : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v))
    (hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = none)
    (hA1 : (A h).1 = some (.call k n args r ps))
    (hin : (M.simage p_ends).io.input n args = some 0)
    (htk : (S.lastS os h).threads k = some t) :
    ((List.range [1, 1].length).map fun d =>
      ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
        endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d])).sum ≤ endsBoundS (M := M) h := by
  have hnext0 : endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) 0]) = 0 :=
    endsB_of_some_ne_one (fun hh2 => by cases hh2)
      (firstAnswer_beforeHwS_append_fill hh hfa hA1 hin htk)
  have hnext1 : endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) 1]) = 1 :=
    endsB_of_some_one (firstAnswer_beforeHwS_append_fill hh hfa hA1 hin htk)
  have hsum : ((List.range [1, 1].length).map fun d =>
        ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
          endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d])).sum = 1 / 2 := by
    show ((List.range 2).map fun d =>
        ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
          endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d])).sum = 1 / 2
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.map_nil, List.sum_nil, List.sum_cons, List.range_zero,
      hnext0, hnext1, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      show ([1, 1] : List Nat).getD 0 0 = 1 from rfl,
      show ([1, 1] : List Nat).getD 1 0 = 1 from rfl,
      show ([1, 1] : List Nat).sum = 2 from rfl, Nat.cast_one, Nat.cast_ofNat,
      mul_zero, mul_one, add_zero, zero_add, one_add_one_eq_two]
  exact le_of_eq (hsum.trans (endsB_of_none hfa).symm)

open Classical in
/-- The weighted sum bound along the filled picks of `p_ends`, from the step bound at every
    filled pick. -/
theorem ends_sum_le_endsB {M : CodeModel} {os : S.Os} {hw : S.SHw} {A : S.SAdversary}
    {n : Nat} {h : List S.SChoice}
    (ih : ∀ h : List S.SChoice, S.ReachedSF (M.simage p_ends) os hw A h →
      Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
        (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
          then (1 : ℚ) else 0) n h ≤ endsBoundS (M := M) h)
    (hreach_fill : ∀ d, d < 2 →
      S.ReachedSF (M.simage p_ends) os hw A (h ++ [S.fillS os hw h (A h) d])) :
    ((List.range [1, 1].length).map fun d =>
      ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
        Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
          (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
            then (1 : ℚ) else 0) n (h ++ [S.fillS os hw h (A h) d])).sum ≤
    ((List.range [1, 1].length).map fun d =>
      ((([1, 1] : List Nat).getD d 0 : ℚ) / (([1, 1] : List Nat).sum : ℚ)) *
        endsBoundS (M := M) (h ++ [S.fillS os hw h (A h) d])).sum := by
  apply sum_le_sum_range
  intro d hd
  exact mul_le_mul_of_nonneg_left
    (ih _ (hreach_fill d (show d < 2 from List.mem_range.mp hd)))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

open Classical in
/-- One step of the ending bound of `p_ends` when the pick draws: the bound along the filled
    picks averages to at most the bound along the history. -/
theorem ends_expOfG_le_some {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hf : M.srules.forms p_ends = [p_ends]) {A : S.SAdversary} {n : Nat}
    (ih : ∀ h : List S.SChoice, S.ReachedSF (M.simage p_ends) os hw A h →
      Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
        (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
          then (1 : ℚ) else 0) n h ≤ endsBoundS (M := M) h)
    (hvalid : S.ValidSF (M.simage p_ends) os hw A)
    {h : List S.SChoice} (hreach : S.ReachedSF (M.simage p_ends) os hw A h)
    {ws : List Nat} (hdraw : S.drawS (M.simage p_ends) (A h) = some ws)
    (hosf : os.freshRandom = true) :
    Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
      (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
        then (1 : ℚ) else 0) (n + 1) h ≤ endsBoundS (M := M) h := by
  simp only [expOfG, hdraw]
  obtain ⟨hws, k, n, args, r, ps, hA1, hin⟩ := drawS_some_ends hf hdraw
  subst hws
  have hW : (([1, 1].sum : Nat) : ℚ) ≠ 0 := by
    show ((2 : Nat) : ℚ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero 1
  have hreach_fill : ∀ d, d < 2 →
      S.ReachedSF (M.simage p_ends) os hw A (h ++ [S.fillS os hw h (A h) d]) :=
    fun d hd => by
      have hrf := ends_reached_fill hreach hd hdraw hosf
      simpa only [S.fillSF, hosf] using hrf
  refine le_trans (ends_sum_le_endsB ih hreach_fill) ?_
  cases hfa : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) with
    | some v =>
        by_cases hv : v = 1
        · subst hv
          exact endsB_sum_const hW
            (fun d => endsB_of_some_one (firstAnswer_beforeHwS_append_some hfa))
            (endsB_of_some_one hfa)
        · exact endsB_sum_const hW
            (fun d => endsB_of_some_ne_one hv (firstAnswer_beforeHwS_append_some hfa))
            (endsB_of_some_ne_one hv hfa)
    | none =>
        by_cases hbad : ∃ ch ∈ h, ch.1 = some .crash ∨
            ∃ a v, ch.1 = some (.fault a v)
        · exact endsB_sum_const hW
            (fun d => endsB_of_none (by
              rw [firstAnswer_beforeHwS_append_of_bad hbad, hfa]))
            (endsB_of_none hfa)
        · have hh := not_bad_all_of_not_exists hbad
          obtain ⟨t, htk⟩ := ends_threads_of_valid_call hvalid hreach hA1 hdraw hosf
          exact endsB_sum_none_not_bad hh hfa hA1 hin htk

open Classical in
/-- The expectation of not ending within `100` steps at `p_ends` is at most `endsBoundS`, for every
    valid adversary. -/
theorem ends_expOfG_le {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {A : S.SAdversary}
    (hvalid : S.ValidSF (M.simage p_ends) os hw A) :
    ∀ (n : Nat) (h : List S.SChoice), S.ReachedSF (M.simage p_ends) os hw A h →
      Ref.expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw) A
        (fun hh => if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS hh)
          then (1 : ℚ) else 0) n h ≤ endsBoundS (M := M) h := by
  have hosf : os.freshRandom = true := (hos0.freshRandom (by
    show decide (17 ∈ rowsOfText p_ends) = true
    rw [pEnds_text.2.1]
    simp only [decide_eq_true_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
  intro n
  induction n with
  | zero =>
      intro h hreach
      show (if S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS h) then (1 : ℚ)
        else 0) ≤ endsBoundS (M := M) h
      by_cases hwe : S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS h)
      · have hfa1 : S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some 1 := by
          by_contra hne
          exact ends_not_withoutEnd_of_not_one hE hf ht hos hos0 hhw hvalid hreach hne hwe
        rw [if_pos hwe, endsB_of_some_one hfa1]
      · rw [if_neg hwe]
        exact endsBoundS_nonneg h
  | succ n ih =>
      intro h hreach
      cases hdraw : S.drawS (M.simage p_ends) (A h) with
      | none => exact ends_expOfG_le_none hf ih hreach hdraw hosf
      | some ws => exact ends_expOfG_le_some hf ih hvalid hreach hdraw hosf
/-- The probabilistic guarantees of `p_ends` on S, under (E) and (S): the declared ending
    bound `1/2`, the remaining components vacuous for its header. -/
theorem k3m1_ends_probGuaranteesS {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) :
    S.ProbGuaranteesS (M.simage p_ends) os hw := by
  have hc17 : (M.scontract p_ends).freshRandom = true := by
    show decide (17 ∈ rowsOfText p_ends) = true
    rw [pEnds_text.2.1]
    simp only [decide_eq_true_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hf_os : os.freshRandom = true := (hos0.freshRandom hc17).1
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    by_cases hq : q = 0
    · subst hq
      have hr0 : (M.simage p_ends).decl.random 0 = [1, 1] := pEnds_decl.2
      rw [hr0] at hws
      subst hws
      simp only [List.sum_cons, List.sum_nil]
      omega
    · have hrq : (M.simage p_ends).decl.random q = [] :=
        Gabbro.Core.Goal.M1.ProbB.pEnds_random.2 q hq
      rw [hrq] at hws
      exact absurd hws.symm hne
  · intro A hvalid _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem m
      have hends : (M.simage p_ends).decl.ends = [(0, 100, 1, 2)] := pEnds_decl.1
      rw [hends] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
      have hprob : S.probSF (M.simage p_ends) os hw A
          (fun h => S.WithoutEndS (M.simage p_ends) os 0 100 (S.beforeHwS h)) m ≤ 1 / 2 := by
        rw [Gabbro.Core.Goal.M1.ProbFresh.probSF_of_fresh hf_os]
        have hle := ends_expOfG_le hE hf ht hos hos0 hhw hvalid m [] ReachedG.nil
        have hB : endsBoundS (M := M) ([] : List S.SChoice) = 1 / 2 := endsB_of_none rfl
        rw [hB] at hle
        exact hle
      have h12 : (1 : ℚ) - ((1 : Nat) : ℚ) / ((2 : Nat) : ℚ) = 1 / 2 := by
        simp only [Nat.cast_one, Nat.cast_ofNat]
        exact (eq_sub_of_add_eq (add_halves (1 : ℚ))).symm
      exact le_trans hprob (le_of_eq h12.symm)
    · intro c hc
      have hterm : (M.simage p_ends).decl.terminates c = false := ends_decl_terminates_false
      rw [hterm] at hc
      cases hc
    · intro c b hb
      have hexp : (M.simage p_ends).decl.expected c = none := ends_decl_expected_none
      rw [hexp] at hb
      cases hb
    · intro q p r A' ℓ hpriv
      have hpriv' : (M.simage p_ends).decl.privacy q = none := ends_decl_privacy_none
      rw [hpriv'] at hpriv
      cases hpriv
    · intro q p r b hguess
      have hguess' : (M.simage p_ends).decl.guess q = none := ends_decl_guess_none
      rw [hguess'] at hguess
      cases hguess

end Gabbro.Core.Goal.M1