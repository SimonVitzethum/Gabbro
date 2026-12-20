module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist2Rest

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- One reached-history step at `p_priv` after a receive whose draw is empty:
    the `some m`, `none` case of `priv_hist_facts_step`, factored out. -/
theorem priv_hist_facts_step_recv_none {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    {m : Msg} (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = some m)
    (hrnd : randomDraw (Decl.ofText p_priv) (recvChoice (lastState (M.init p_priv) h0) 0 m).1 = none)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (recvChoice (lastState (M.init p_priv) h0) 0 m).1).map (fun r => r.2.2)) d) :
    InvPriv (lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m]) ∧
        (lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ctl 0).pc = pPrivD.length + 25 ∧
        (lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m]) = 0) ∧
    (∀ ch ∈ (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m]),
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ ((lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])) ∧
    (pPrivD.length + 7 ≤ ((lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])) ∧
    (pPrivD.length + 10 ≤ ((lastState (M.init p_priv) (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [recvChoice (lastState (M.init p_priv) h0) 0 m])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hrecvFacts := priv_recv_facts hf hc ha hinv hstarted hrecvAt hd
  obtain ⟨hstep, hinv', hex', hnewOther, hended', hpc'⟩ := hrecvFacts
  obtain ⟨m', hf1', hqid', hnew'⟩ := hex'
  have hacts' : actsCount 0 (h0 ++
      [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = actsCount 0 h0 :=
    actsCount_append_withDraw_recv_gen hf1'
  have hasks' : ∀ q, asksBy 0 q (h0 ++
      [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = asksBy 0 q h0 :=
    fun q => asksBy_append_withDraw_recv_gen hf1'
  have hrnd' : randomDraw (Decl.ofText p_priv) (recvChoice u 0 m).1 = none := hrnd
  have hwd : withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d =
      recvChoice u 0 m := withDraw_of_none hrnd'
  rw [hwd] at hstep hinv' hf1' hnew' hnewOther hended' hpc'
  have hf1'' := hf1'
  have hqid'' := hqid'
  have hnew'' := hnew'
  have hlast : lastState (M.init p_priv) (h0 ++ [recvChoice u 0 m]) = (recvChoice u 0 m).2 := lastState_append_singleton_gen
  rw [hlast]
  refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, hactu⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hpc', hpcu, ← hwd, hacts']
      · rw [hended', hendu]
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [hpc', hpcu]
      · rw [hended', hendu]
      · rw [← hwd, hacts', hactu]
  · intro q
    by_cases hqq : q = m.qid
    · subst hqq
      have hvp : recvPred 0 m.qid
          (viewOf (Decl.ofText p_priv) (recvChoice u 0 m)) = true := by
        by_cases hc1 : (Decl.ofText p_priv).random m.qid ≠ [] ∨
            ((Decl.ofText p_priv).privacy m.qid).isSome
        · exact recvPred_viewOf_recvChoice_true_pos_gen hc1
        · exact recvPred_viewOf_recvChoice_true_neg_gen hc1
      have hcnt : recvEvCount (Decl.ofText p_priv) 0 m.qid
          (h0 ++ [recvChoice u 0 m]) = recvEvCount (Decl.ofText p_priv) 0 m.qid h0 + 1 := by
        rw [recvEvCount_append]
        simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons,
          List.length_nil, Bool.false_eq_true, if_false]
      constructor
      · intro hnone
        rw [hnew''] at hnone
        cases hnone
      · intro hzero
        rw [hcnt] at hzero
        exact (Nat.succ_ne_zero _ hzero).elim
    · have hvp : recvPred 0 q
          (viewOf (Decl.ofText p_priv) (recvChoice u 0 m)) = false := by
        have hne : m.qid ≠ q := fun hh => hqq hh.symm
        by_cases hc1 : (Decl.ofText p_priv).random m.qid ≠ [] ∨
            ((Decl.ofText p_priv).privacy m.qid).isSome
        · exact recvPred_viewOf_recvChoice_false_pos_gen hc1 hne
        · exact recvPred_viewOf_recvChoice_false_neg_gen hc1 hne
      have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
          (h0 ++ [recvChoice u 0 m]) = recvEvCount (Decl.ofText p_priv) 0 q h0 := by
        rw [recvEvCount_append]
        simp only [hvp, List.filter_cons, List.filter_nil, ↓reduceIte, List.length_nil,
          Nat.add_zero, Bool.false_eq_true, if_false]
      rw [hnewOther q hqq, hcnt]
      exact hnewest q
  · intro ch hch
    simp only [List.mem_append, List.mem_singleton] at hch
    rcases hch with hch | rfl
    · exact hform ch hch
    · refine ⟨?_, ?_⟩
      · intro c1 r' vv' dd' cell' w' rd' heq
        rw [hf1''] at heq
        simp only [Option.some.injEq] at heq
        cases heq
      · intro c2 m2 heq
        rw [hf1''] at heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
        exact heq.1.symm
  · intro hle
    have hge : 1 ≤ asksBy 0 0 h0 := hask0 (hpc' ▸ hle)
    rw [← hwd, hasks' 0]
    exact hge
  · intro hle
    have hge : 1 ≤ asksBy 0 1 h0 := hask1 (hpc' ▸ hle)
    rw [← hwd, hasks' 1]
    exact hge
  · intro hle
    have hge : 1 ≤ asksBy 0 2 h0 := hask2 (hpc' ▸ hle)
    rw [← hwd, hasks' 2]
    exact hge

/-- One reached-history step at `p_priv` after a receive whose draw is present:
    the `some m`, `some` case of `priv_hist_facts_step`, factored out. -/
theorem priv_hist_facts_step_recv_some {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false)
    {m : Msg} (hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) = some m)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (recvChoice (lastState (M.init p_priv) h0) 0 m).1).map (fun r => r.2.2)) d) :
    InvPriv (lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d]) ∧
        (lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ctl 0).pc = pPrivD.length + 25 ∧
        (lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d]) = 0) ∧
    (∀ ch ∈ (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d]),
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ ((lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])) ∧
    (pPrivD.length + 7 ≤ ((lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])) ∧
    (pPrivD.length + 10 ≤ ((lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (recvChoice (lastState (M.init p_priv) h0) 0 m) d])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hstarted : u.ref.started 0 = true := priv_started0 hinv
  have hrecvFacts := priv_recv_facts hf hc ha hinv hstarted hrecvAt hd
  obtain ⟨hstep, hinv', hex', hnewOther, hended', hpc'⟩ := hrecvFacts
  obtain ⟨m', hf1', hqid', hnew'⟩ := hex'
  have hacts' : actsCount 0 (h0 ++
      [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = actsCount 0 h0 :=
    actsCount_append_withDraw_recv_gen hf1'
  have hasks' : ∀ q, asksBy 0 q (h0 ++
      [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) = asksBy 0 q h0 :=
    fun q => asksBy_append_withDraw_recv_gen hf1'
  have hlast : lastState (M.init p_priv) (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
(withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d).2 := lastState_append_singleton_gen
  rw [hlast]
  refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, hactu⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hpc', hpcu, hacts']
      · rw [hended', hendu]
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [hpc', hpcu]
      · rw [hended', hendu]
      · rw [hacts', hactu]
  · intro q
    by_cases hqq : q = m.qid
    · subst hqq
      have hvp : recvPred 0 m.qid
          (viewOf (Decl.ofText p_priv)
            (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d)) = true := by
        by_cases hc1 : (Decl.ofText p_priv).random m'.qid ≠ [] ∨
            ((Decl.ofText p_priv).privacy m'.qid).isSome = true
        · rw [← hqid']; exact recvPred_viewOf_withDraw_true_pos_gen (m' := m') hf1' hc1
        · rw [← hqid']; exact recvPred_viewOf_withDraw_true_neg_gen (m' := m') hf1' hc1
      have hcnt : recvEvCount (Decl.ofText p_priv) 0 m.qid
          (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
          recvEvCount (Decl.ofText p_priv) 0 m.qid h0 + 1 :=
        recvEvCount_append_withDraw_true_gen hvp
      constructor
      · intro hnone
        rw [hnew'] at hnone
        cases hnone
      · intro hzero
        rw [hcnt] at hzero
        exact (Nat.succ_ne_zero _ hzero).elim
    · have hvp : recvPred 0 q
          (viewOf (Decl.ofText p_priv)
            (withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d)) = false := by
        have hne : m.qid ≠ q := fun hh => hqq hh.symm
        by_cases hc1 : (Decl.ofText p_priv).random m'.qid ≠ [] ∨
            ((Decl.ofText p_priv).privacy m'.qid).isSome = true
        · exact recvPred_viewOf_withDraw_false_pos_gen hf1' hc1 (by rw [hqid']; exact hne)
        · exact recvPred_viewOf_withDraw_false_neg_gen hf1' hc1 (by rw [hqid']; exact hne)
      have hcnt : recvEvCount (Decl.ofText p_priv) 0 q
          (h0 ++ [withDraw (Decl.ofText p_priv) u (recvChoice u 0 m) d]) =
          recvEvCount (Decl.ofText p_priv) 0 q h0 :=
        recvEvCount_append_withDraw_false_gen hvp
      rw [hnewOther q hqq, hcnt]
      exact hnewest q
  · intro ch hch
    simp only [List.mem_append, List.mem_singleton] at hch
    rcases hch with hch | rfl
    · exact hform ch hch
    · refine ⟨?_, ?_⟩
      · intro c1 r' vv' dd' cell' w' rd' heq
        rw [hf1'] at heq
        simp only [Option.some.injEq] at heq
        cases heq
      · intro c2 m2 heq
        rw [hf1'] at heq
        simp only [Option.some.injEq, CEv.env.injEq, Step.recv.injEq] at heq
        exact heq.1.symm
  · intro hle
    have hge : 1 ≤ asksBy 0 0 h0 := hask0 (hpc' ▸ hle)
    rw [hasks' 0]
    exact hge
  · intro hle
    have hge : 1 ≤ asksBy 0 1 h0 := hask1 (hpc' ▸ hle)
    rw [hasks' 1]
    exact hge
  · intro hle
    have hge : 1 ≤ asksBy 0 2 h0 := hask2 (hpc' ▸ hle)
    rw [hasks' 2]
    exact hge

/-- One reached-history step at `p_priv` at a waiting call: the non-started
    case of `priv_hist_facts_step`, factored out. -/
theorem priv_hist_facts_step_wait {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hcond : ¬ ((lastState (M.init p_priv) h0).ref.started 0 = true ∧ (lastState (M.init p_priv) h0).ref.ended 0 = false))
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    InvPriv (lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [(none, (lastState (M.init p_priv) h0))]) ∧
        (lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ctl 0).pc = pPrivD.length + 25 ∧
        (lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [(none, (lastState (M.init p_priv) h0))]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [(none, (lastState (M.init p_priv) h0))]) = 0) ∧
    (∀ ch ∈ (h0 ++ [(none, (lastState (M.init p_priv) h0))]),
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ ((lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [(none, (lastState (M.init p_priv) h0))])) ∧
    (pPrivD.length + 7 ≤ ((lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [(none, (lastState (M.init p_priv) h0))])) ∧
    (pPrivD.length + 10 ≤ ((lastState (M.init p_priv) (h0 ++ [(none, (lastState (M.init p_priv) h0))])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [(none, (lastState (M.init p_priv) h0))])) := by
  set u := lastState (M.init p_priv) h0 with hu
  have hlast : lastState (M.init p_priv) (h0 ++ [(none, u)]) = u := lastState_append_singleton_gen
  rw [hlast]
  have hacts0 : actsCount 0 (h0 ++ [(none, u)]) = actsCount 0 h0 := by
    rw [actsCount_append]
    rfl
  have hasks0 : ∀ q, asksBy 0 q (h0 ++ [(none, u)]) = asksBy 0 q h0 := by
    intro q
    rw [asksBy_append]
    simp only [CEv.emit, List.countP_nil, Nat.add_zero]
  refine ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hpcEnd with ⟨hpcu, hendu⟩ | ⟨hpcu, hendu, hactu⟩
    · exact Or.inl ⟨by rw [hacts0]; exact hpcu, hendu⟩
    · exact Or.inr ⟨hpcu, hendu, by rw [hacts0]; exact hactu⟩
  · intro q
    have hcnt : recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [(none, u)]) =
        recvEvCount (Decl.ofText p_priv) 0 q h0 := by
      rw [recvEvCount_append]
      simp only [recvPred_viewOf_none_gen, List.filter_cons, List.filter_nil, ↓reduceIte,
        List.length_nil, Nat.add_zero, Bool.false_eq_true, if_false]
    rw [hcnt]
    exact hnewest q
  · intro ch hch
    simp only [List.mem_append, List.mem_singleton] at hch
    rcases hch with hch | rfl
    · exact hform ch hch
    · refine ⟨?_, ?_⟩
      · intro c1 r' vv' dd' cell' w' rd' heq
        cases heq
      · intro c2 m2 heq
        cases heq
  · intro hle
    rw [hasks0 0]
    exact hask0 hle
  · intro hle
    rw [hasks0 1]
    exact hask1 hle
  · intro hle
    rw [hasks0 2]
    exact hask2 hle

theorem priv_hist_facts_step {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h0 : List Choice} {d : Nat}
    (hinv : InvPriv (lastState (M.init p_priv) h0))
    (hpcEnd : (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + actsCount 0 h0 ∧
        (lastState (M.init p_priv) h0).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h0).ctl 0).pc = pPrivD.length + 25 ∧ (lastState (M.init p_priv) h0).ref.ended 0 = true ∧ actsCount 0 h0 = 26))
    (hnewest : ∀ q, newestReceived (lastState (M.init p_priv) h0).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h0 = 0)
    (hform : ∀ ch ∈ h0, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0))
    (hask0 : pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 0 h0)
    (hask1 : pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 1 h0)
    (hask2 : pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h0).ctl 0).pc → 1 ≤ asksBy 0 2 h0)
    (hd : Drawable ((randomDraw (Decl.ofText p_priv)
      (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) d) :
    InvPriv (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    ((((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc =
        10 + actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc = pPrivD.length + 25 ∧
        (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref.ended 0 = true ∧
        actsCount 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]) = 0) ∧
    (∀ ch ∈ (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0]),
      (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m2, r ≠ some (.recv c2 m2)) ∧
      (∀ c2 m2, ch.1 = some (.env (.recv c2 m2)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 0 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (pPrivD.length + 7 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 1 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) ∧
    (pPrivD.length + 10 ≤ ((lastState (M.init p_priv) (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])).ctl 0).pc →
      1 ≤ asksBy 0 2 (h0 ++ [match (randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d | none => privAdv hw (M.init p_priv) a h0])) := by
  by_cases hcond : (lastState (M.init p_priv) h0).ref.started 0 = true ∧
      (lastState (M.init p_priv) h0).ref.ended 0 = false
  · cases hrecvAt : recvAtPriv a (lastState (M.init p_priv) h0) with
    | none =>
      exact priv_hist_facts_step_none hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hrecvAt hd
    | some m =>
      have hAdv : privAdv hw (M.init p_priv) a h0 =
          recvChoice (lastState (M.init p_priv) h0) 0 m :=
        schedAdv_recv (code := elaborateText p_priv) (hw := hw) (m := m) hcond hrecvAt
      rw [hAdv] at hd
      set rd := randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 with hrddef
      cases hrnd : rd with
      | none =>
        simp only [Option.map_none]
        rw [hAdv]
        exact priv_hist_facts_step_recv_none hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2
          hcond hrecvAt (by rw [← hAdv]; exact hrnd) hd
      | some ws =>
        simp only [Option.map_some]
        rw [hAdv]
        exact priv_hist_facts_step_recv_some hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2
          hcond hrecvAt hd
  · have hAdv : privAdv hw (M.init p_priv) a h0 =
        (none, lastState (M.init p_priv) h0) :=
      schedAdv_wait (c := 0) (recvAt := recvAtPriv a) hcond
    have hrnd : randomDraw (Decl.ofText p_priv) (privAdv hw (M.init p_priv) a h0).1 =
        none := by
      rw [hAdv]
      rfl
    have hmatch : (match (randomDraw (Decl.ofText p_priv)
          (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2) with
        | some val => withDraw (Decl.ofText p_priv) (lastState (M.init p_priv) h0) (privAdv hw (M.init p_priv) a h0) d
        | none => privAdv hw (M.init p_priv) a h0) =
        privAdv hw (M.init p_priv) a h0 :=
      match_map_none_gen (u := lastState (M.init p_priv) h0) (d := d) (show ((randomDraw (Decl.ofText p_priv)
        (privAdv hw (M.init p_priv) a h0).1).map (fun r => r.2.2)) = none from by
      rw [hrnd]
      simp only [Option.map_none])
    rw [hmatch, hAdv]
    exact priv_hist_facts_step_wait hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hcond hd

end Gabbro.Core.Goal.M1
