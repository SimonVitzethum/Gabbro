module

public import Core.Trusted.Proofs.Code.FairRuns
public import Core.Trusted.Goal

/-
  The progress leg over fair runs is at least as strong as progress as a possibility: if every started
  context that has not ended acts again on every fair infinite run from the start, then from every reachable
  state such a context can act again. The fair run is the path to the state followed by a fair run from it
  (`fairRun_exists`); a final run only waits, so every step up to an action is a step of A.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A finite run as indexed states and labels. -/
theorem reaches_indexed {code : Code} {decl : Decl} {hw : Hw} {u s : CSys}
    (h : Reaches (CStep code decl hw) u s) :
    ∃ (k : Nat) (p : Nat → CSys) (l : Nat → Option CEv), p 0 = u ∧ p k = s ∧
      ∀ j, j < k → CStep code decl hw (p j) (l j) (p (j + 1)) := by
  induction h with
  | refl s => exact ⟨0, fun _ => s, fun _ => none, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @cons s0 t u e hst _ ih =>
    obtain ⟨k, p, l, hp0, hpk, hstep⟩ := ih
    refine ⟨k + 1, fun j => if j = 0 then s0 else p (j - 1), fun j => if j = 0 then e else l (j - 1),
      rfl, ?_, ?_⟩
    · show (if k + 1 = 0 then s0 else p (k + 1 - 1)) = u
      rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      exact hpk
    · intro j hj
      cases j with
      | zero =>
        show CStep code decl hw (if 0 = 0 then s0 else p (0 - 1)) (if 0 = 0 then e else l (0 - 1))
          (if 0 + 1 = 0 then s0 else p (0 + 1 - 1))
        rw [if_pos rfl, if_pos rfl, if_neg (Nat.succ_ne_zero 0), Nat.add_sub_cancel, hp0]
        exact hst
      | succ j =>
        show CStep code decl hw (if j + 1 = 0 then s0 else p (j + 1 - 1)) (if j + 1 = 0 then e else l (j + 1 - 1))
          (if j + 1 + 1 = 0 then s0 else p (j + 1 + 1 - 1))
        rw [if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero (j + 1)),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact hstep j (by omega)

/-- A step of A starts in a state that is not final. -/
theorem cstep_not_final {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {e : Option CEv}
    (h : CStep code decl hw u e v) : ¬ CodeFinal decl u := by
  cases h with
  | act hnf _ _ _ _ _ => exact hnf
  | env hnf _ => exact hnf

/-- A final run only waits from then on. -/
theorem final_waits {code : Code} {decl : Decl} {hw : Hw} {st : Nat → CSys} {lb : Nat → Option CEv}
    (hrun : ∀ n, CStepOrWait code decl hw (st n) (lb n) (st (n + 1))) (i : Nat) (hf : CodeFinal decl (st i)) :
    ∀ d, st (i + d) = st i ∧ lb (i + d) = none := by
  have wait : ∀ n, CodeFinal decl (st n) → lb n = none ∧ st (n + 1) = st n := by
    intro n hfn
    rcases hrun n with hs | ⟨_, hl, hst⟩
    · exact absurd hfn (cstep_not_final hs)
    · exact ⟨hl, hst⟩
  intro d
  induction d with
  | zero => exact ⟨rfl, (wait i hf).1⟩
  | succ d ih =>
    have hfd : CodeFinal decl (st (i + d)) := by rw [ih.1]; exact hf
    have hwt := wait (i + d) hfd
    have hs : st (i + (d + 1)) = st i := by
      show st (i + d + 1) = st i
      rw [hwt.2, ih.1]
    refine ⟨hs, (wait (i + (d + 1)) ?_).1⟩
    rw [hs]
    exact hf

/-- Steps of A from `a` through `a + j` form a finite run that takes every label on the way. -/
theorem steps_reachesBy {code : Code} {decl : Decl} {hw : Hw} {st : Nat → CSys} {lb : Nat → Option CEv} :
    ∀ j a, (∀ i, a ≤ i → i ≤ a + j → CStep code decl hw (st i) (lb i) (st (i + 1))) →
      ∃ es, ReachesBy (CStep code decl hw) (st a) es (st (a + j + 1)) ∧ ∀ i, a ≤ i → i ≤ a + j → lb i ∈ es := by
  intro j
  induction j with
  | zero =>
    intro a h
    refine ⟨[lb a], ReachesBy.cons (lb a) (h a (Nat.le_refl a) (Nat.le_refl a)) (ReachesBy.refl _), ?_⟩
    intro i h1 h2
    have : i = a := by omega
    rw [this]
    exact List.mem_singleton_self _
  | succ j ih =>
    intro a h
    obtain ⟨es, hr, hmem⟩ := ih (a + 1) (fun i h1 h2 => h i (by omega) (by omega))
    have he : a + 1 + j + 1 = a + (j + 1) + 1 := by omega
    rw [he] at hr
    refine ⟨lb a :: es, ReachesBy.cons (lb a) (h a (Nat.le_refl a) (by omega)) hr, ?_⟩
    intro i h1 h2
    by_cases hi : i = a
    · rw [hi]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hmem i (by omega) (by omega))

/-- Progress on every fair run from `u₀` gives progress as a possibility from every reachable state. -/
theorem progress_possible {code : Code} {decl : Decl} {hw : Hw} {u₀ s : CSys}
    (hprog : ∀ state label, IsInfRun code decl hw u₀ state label → FairRun code decl hw state label →
      ∀ n c, (state n).ref.started c = true → decl.outside c = false → (state n).ref.ended c = false →
        ∃ m, n ≤ m ∧ ActsAt label m c)
    (hreach : Reaches (CStep code decl hw) u₀ s) (c : Ctx) (hst : s.ref.started c = true)
    (ho : decl.outside c = false) (hen : s.ref.ended c = false) :
    ∃ es t, ReachesBy (CStep code decl hw) s es t ∧ ∃ r v, some (CEv.act c r v) ∈ es := by
  obtain ⟨k, p, l, hp0, hpk, hstep⟩ := reaches_indexed hreach
  obtain ⟨st, lb, ⟨hst0, hrun⟩, hfair⟩ := fairRun_exists code decl hw s
  let state : Nat → CSys := fun n => if n < k then p n else st (n - k)
  let label : Nat → Option CEv := fun n => if n < k then l n else lb (n - k)
  have hstate_ge : ∀ n, k ≤ n → state n = st (n - k) := fun n hn => if_neg (Nat.not_lt.mpr hn)
  have hlabel_ge : ∀ n, k ≤ n → label n = lb (n - k) := fun n hn => if_neg (Nat.not_lt.mpr hn)
  have hinf : IsInfRun code decl hw u₀ state label := by
    refine ⟨?_, fun n => ?_⟩
    · by_cases hk : 0 < k
      · exact (if_pos hk).trans hp0
      · have hk0 : k = 0 := by omega
        rw [hstate_ge 0 (by omega), Nat.zero_sub, hst0, ← hpk, hk0, hp0]
    · by_cases h1 : n + 1 < k
      · have e1 : state n = p n := if_pos (by omega)
        have e2 : label n = l n := if_pos (by omega)
        have e3 : state (n + 1) = p (n + 1) := if_pos h1
        rw [e1, e2, e3]
        exact Or.inl (hstep n (by omega))
      · by_cases h2 : n < k
        · have hn : n + 1 = k := by omega
          have e1 : state n = p n := if_pos h2
          have e2 : label n = l n := if_pos h2
          rw [e1, e2, hstate_ge (n + 1) (by omega), hn, Nat.sub_self, hst0, ← hpk, ← hn]
          exact Or.inl (hstep n (by omega))
        · rw [hstate_ge n (by omega), hlabel_ge n (by omega), hstate_ge (n + 1) (by omega),
            show n + 1 - k = n - k + 1 by omega]
          exact hrun (n - k)
  have hfair' : FairRun code decl hw state label := by
    intro c' hinf' N
    have hst' : ∀ N, ∃ m, N ≤ m ∧ Enabled code decl hw (st m) c' := by
      intro N
      obtain ⟨m, hm, he⟩ := hinf' (N + k)
      refine ⟨m - k, by omega, ?_⟩
      rw [hstate_ge m (by omega)] at he
      exact he
    obtain ⟨m, hm, ha⟩ := hfair c' hst' N
    refine ⟨m + k, by omega, ?_⟩
    obtain ⟨r, v, hl⟩ := ha
    refine ⟨r, v, ?_⟩
    rw [hlabel_ge (m + k) (by omega), Nat.add_sub_cancel]
    exact hl
  have hsk : state k = s := by rw [hstate_ge k (Nat.le_refl k), Nat.sub_self]; exact hst0
  obtain ⟨m, hkm, r, v, hact⟩ := hprog state label hinf hfair' k c (by rw [hsk]; exact hst) ho
    (by rw [hsk]; exact hen)
  rw [hlabel_ge m hkm] at hact
  have hsteps : ∀ i, 0 ≤ i → i ≤ 0 + (m - k) → CStep code decl hw (st i) (lb i) (st (i + 1)) := by
    intro i _ hi
    rcases hrun i with hs | ⟨hf, _, _⟩
    · exact hs
    · exfalso
      have hwt := (final_waits hrun i hf (m - k - i)).2
      rw [show i + (m - k - i) = m - k by omega, hact] at hwt
      cases hwt
  obtain ⟨es, hr, hmem⟩ := steps_reachesBy (m - k) 0 hsteps
  rw [hst0] at hr
  refine ⟨es, _, hr, r, v, ?_⟩
  rw [← hact]
  exact hmem (m - k) (Nat.zero_le _) (by omega)

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The goal implies progress as a possibility: from every reachable state of an accepted program, a started
    context of the program that has not ended can act again. -/
theorem goal_progress_possible {K : Nat → Row} {M : CodeModel} (hg : GabbroGoal K M) {p : String} {h : Hw}
    (hacc : M.accepts p) (hrows : M.rowsHold K p h) {s : CSys} (hreach : Reaches (M.step p h) (M.init p) s)
    (c : Ctx) (hst : s.ref.started c = true) (ho : (M.decl p).outside c = false)
    (hen : s.ref.ended c = false) :
    ∃ es t, ReachesBy (M.step p h) s es t ∧ ∃ r v, some (CEv.act c r v) ∈ es :=
  progress_possible (fun state label hi hf => hg.2.2.2.2.2.2.2 p h hacc hrows state label hi hf) hreach c hst ho hen

end Gabbro.Core.Goal
