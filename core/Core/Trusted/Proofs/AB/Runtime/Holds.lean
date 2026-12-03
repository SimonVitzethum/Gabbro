module

public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Runtime.Fifo
public import Core.Trusted.Proofs.AB.Runtime.Join

/-
  The runtime of B holds for the reading of a code run that keeps A's guarantees, crashes included: second
  part of the proof that A's runs are B's executions.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The happens-before order of the reading of a code run that keeps A's guarantees goes forward. -/
theorem reading_hb_forward {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hg : RunGuarantees decl (State.empty dom) run) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom)
    (reading_sw_forward dom horig rfl hg.confinement hg.outsideCleared hg.faithful) hb

theorem readStep_lockWait_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {l : Nat}
    (h : readStep s evs r = .lockWait c l) : r = .lockWait c l := by
  cases r with
  | lockWait c' l' => cases h; rfl
  | _ => cases h

theorem readStep_lockAcquire_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {l rank : Nat}
    (h : readStep s evs r = .lockAcquire c l rank) : r = .lockAcquire c l rank := by
  cases r with
  | lockAcquire c' l' rank' => cases h; rfl
  | _ => cases h

/-- The waits for one lock in the reading are ordered by their hand-over. -/
theorem reading_waitsOrdered (dom : Ctx → Domain) (run : Run) :
    ∀ i j c c' l, (Execution.ofList (readRun (State.empty dom) [] run) dom).event i = some (.lockWait c l) →
      (Execution.ofList (readRun (State.empty dom) [] run) dom).event j = some (.lockWait c' l) → i ≠ j →
      Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j ∨
        Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) j i := by
  intro i j c c' l hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Hb.sw (Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, hi, hj⟩)))))))⟩)))
  · exact Or.inr (Hb.sw (Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c', c, l, hj, hi⟩)))))))⟩)))

/-- In the reading, no later waiter takes a lock first. -/
theorem reading_lockFifo {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw)) (hld : LockDiscipline (State.empty dom) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → i < j) :
    ∀ w₁ w₂ a₂ c₁ c₂ l r₂,
      (Execution.ofList (readRun (State.empty dom) [] run) dom).event w₁ = some (.lockWait c₁ l) →
      (Execution.ofList (readRun (State.empty dom) [] run) dom).event w₂ = some (.lockWait c₂ l) → c₁ ≠ c₂ →
      Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) w₁ w₂ →
      (Execution.ofList (readRun (State.empty dom) [] run) dom).event a₂ = some (.lockAcquire c₂ l r₂) →
      Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) w₂ a₂ →
      ¬ (Execution.ofList (readRun (State.empty dom) [] run) dom).CrashBetween w₁ a₂ →
      ∃ a₁ r₁, (Execution.ofList (readRun (State.empty dom) [] run) dom).event a₁ = some (.lockAcquire c₁ l r₁) ∧
        Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) w₁ a₁ ∧
        Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) a₁ a₂ := by
  intro w₁ w₂ a₂ c₁ c₂ l r₂ hw₁ hw₂ _ h12 ha₂ h2a hcb
  have i12 := hfwd _ _ h12
  have i2a := hfwd _ _ h2a
  obtain ⟨hk1, he1⟩ := reading_at (hw₁ : (readRun (State.empty dom) [] run)[w₁]? = _)
  obtain ⟨hk2, he2⟩ := reading_at (hw₂ : (readRun (State.empty dom) [] run)[w₂]? = _)
  obtain ⟨hka, hea⟩ := reading_at (ha₂ : (readRun (State.empty dom) [] run)[a₂]? = _)
  have rw₁ : run[w₁]? = some (.lockWait c₁ l) := by
    rw [List.getElem?_eq_getElem hk1, readStep_lockWait_inv he1.symm]
  have rw₂ : run[w₂]? = some (.lockWait c₂ l) := by
    rw [List.getElem?_eq_getElem hk2, readStep_lockWait_inv he2.symm]
  have ra₂ : run[a₂]? = some (.lockAcquire c₂ l r₂) := by
    rw [List.getElem?_eq_getElem hka, readStep_lockAcquire_inv hea.symm]
  have hnc : ∀ k, w₁ < k → k < a₂ → run[k]? ≠ some .crash := by
    intro k h1 h2 hk
    apply hcb
    have hX : (readRun (State.empty dom) [] run)[k]? = some .crash := by
      rw [reading_at_step hk]
      rfl
    have hw₁' : (readRun (State.empty dom) [] run)[w₁]? = some (.lockWait c₁ l) := hw₁
    have ha₂' : (readRun (State.empty dom) [] run)[a₂]? = some (.lockAcquire c₂ l r₂) := ha₂
    exact ⟨k, hX, hb_to_crash h1 (by rw [hw₁']; rfl) hX, hb_from_crash h2 hX (by rw [ha₂']; rfl)⟩
  obtain ⟨a₁, r₁, h1, h2, ha₁⟩ := fifo_run horig rw₁ rw₂ i12 ra₂ i2a hnc
  have hXa₁ : (readRun (State.empty dom) [] run)[a₁]? = some (.lockAcquire c₁ l r₁) := by
    rw [reading_at_step ha₁]
    rfl
  refine ⟨a₁, r₁, hXa₁, Hb.po ⟨h1, _, _, hw₁, hXa₁, rfl⟩, ?_⟩
  have hl1 : a₁ < run.length := by omega
  have hheld : (stAt dom run (a₁ + 1)).locks l = some (c₁, r₁) := by
    rw [stAt_succ hl1, get_of_some ha₁ hl1]
    exact apply_acquire_locks _ _ _ _
  have hfree : (stAt dom run a₂).locks l = none := by
    have hd := allSteps_at hld hka
    rw [get_of_some ra₂ hka] at hd
    exact hd.2
  have hex : ∃ k, a₁ < k ∧ k ≤ a₂ - 1 ∧ ∃ r, run[k]? = some r ∧ isLockOp l r = true := by
    apply Classical.byContradiction
    intro hno
    have hst := locks_stable (State.empty dom) run l (a₁ + 1) (a₂ - (a₁ + 1)) (by omega) (fun k hk h1' h2' => by
      cases hop : isLockOp l run[k]
      · rfl
      · exact absurd ⟨k, by omega, by omega, run[k], List.getElem?_eq_getElem hk, hop⟩ hno)
    rw [show a₁ + 1 + (a₂ - (a₁ + 1)) = a₂ by omega] at hst
    have h1' : (stAt dom run a₂).locks l = some (c₁, r₁) := hst.trans hheld
    rw [hfree] at h1'
    cases h1'
  obtain ⟨t, ht1, ht2, ⟨r, hr, hop⟩, hfirst⟩ := exists_first _ a₁ (a₂ - 1) hex
  have htl : t < run.length := by omega
  have hlocks : (stAt dom run t).locks l = some (c₁, r₁) := by
    have hst := locks_stable (State.empty dom) run l (a₁ + 1) (t - (a₁ + 1)) (by omega) (fun k hk h1' h2' => by
      cases hop' : isLockOp l run[k]
      · rfl
      · exact absurd ⟨run[k], List.getElem?_eq_getElem hk, hop'⟩ (hfirst k (by omega) (by omega)))
    rw [show a₁ + 1 + (t - (a₁ + 1)) = t by omega] at hst
    exact hst.trans hheld
  have hdt := allSteps_at hld htl
  rw [get_of_some hr htl] at hdt
  rcases isLockOp_true hop with ⟨c, rank, hra⟩ | ⟨c, hrr⟩ | hrc
  · rw [hra] at hdt
    have hd2 : (stAt dom run t).locks l = none := hdt.2
    rw [hlocks] at hd2
    cases hd2
  · rw [hrr] at hdt hr
    obtain ⟨rr, hrr'⟩ := hdt
    have hrr2 : (stAt dom run t).locks l = some (c, rr) := hrr'
    rw [hlocks] at hrr2
    have hcc : c₁ = c := (Prod.mk.inj (Option.some.inj hrr2)).1
    subst hcc
    have hXt : (readRun (State.empty dom) [] run)[t]? = some (.lockRelease c₁ l) := by
      rw [reading_at_step hr]
      rfl
    exact Hb.trans (Hb.po ⟨ht1, _, _, hXa₁, hXt, rfl⟩)
      (release_before_acquire hld l dom (a₂ + 1) a₂ (Nat.lt_succ_self _) t c₁ c₂ r₂ (by omega) hr ra₂)
  · rw [hrc] at hr
    exact absurd hr (hnc t (by omega) (by omega))

/-- In the reading, the order of the events orders the sequentially consistent accesses, and a sequentially
    consistent read names the latest surviving update of its word, which is no earlier than the latest
    sequentially consistent write that no crash lies after. -/
theorem reading_scOrder {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → i < j) :
    ∃ S : Nat → Nat → Prop, (∀ i, ¬ S i i) ∧ (∀ i j k, S i j → S j k → S i k) ∧
      (∀ i j, (Execution.ofList (readRun (State.empty dom) [] run) dom).IsSc i →
        (Execution.ofList (readRun (State.empty dom) [] run) dom).IsSc j → i ≠ j → S i j ∨ S j i) ∧
      (∀ i j, (Execution.ofList (readRun (State.empty dom) [] run) dom).IsSc i →
        (Execution.ofList (readRun (State.empty dom) [] run) dom).IsSc j →
        Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) i j → S i j) ∧
      ∀ j h e a d w v, (Execution.ofList (readRun (State.empty dom) [] run) dom).event j = some (.access h e a d) →
        e.order = .sc → e.kind ≠ .write → e.rf = some w →
        (Execution.ofList (readRun (State.empty dom) [] run) dom).LatestScWrite S e.loc j v →
        w = v ∨ ¬ Hb (Execution.ofList (readRun (State.empty dom) [] run) dom) w v := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j _ _ hne => Nat.lt_or_gt_of_ne hne, fun i j _ _ hb => hfwd i j hb, ?_⟩
  intro j h e a d w v hj _ hk hrf hv
  obtain ⟨_, hwr, hvj, hnc, _⟩ := hv
  obtain ⟨hjl, hrf'⟩ := access_rf (hj : (readRun (State.empty dom) [] run)[j]? = _)
  rw [if_neg hk, hrf] at hrf'
  by_cases hwv : w = v
  · exact Or.inl hwv
  · right
    intro hb
    have hlt := hfwd w v hb
    have hvis := hrf'.symm
    rw [visibleUpdate_eq] at hvis
    obtain ⟨_, _, hmax⟩ := lastWhere_some hvis
    have hlen := readRun_take_length (State.empty dom) run (Nat.le_of_lt hjl)
    have hvj' : v < j := hvj
    have hvl : v < (readRun (State.empty dom) [] (run.take j)).length := by rw [hlen]; exact hvj'
    have hP := hmax v hlt hvl
    have hpre := prefix_get (dom' := dom) hjl
    obtain ⟨h', e', a', d', hv', hw', hl'⟩ := hwr
    have hvpre : (readRun (State.empty dom) [] (run.take j))[v]? = some (.access h' e' a' d') := by
      rw [← hpre v hvl]
      exact hv'
    have hU : updatesIn (readRun (State.empty dom) [] (run.take j)) e.loc
        (readRun (State.empty dom) [] (run.take j))[v]? = true := by
      rw [hvpre]
      show (e'.kind.writes && decide (e'.loc = e.loc)) = true
      rw [hw', decide_eq_true hl']
      rfl
    have hS : survivesIn (readRun (State.empty dom) [] (run.take j)) e.loc v = true := by
      apply survivesIn_iff.mpr
      right
      intro k hk' hvk hck
      exfalso
      apply hnc
      have hkj : k < j := by rw [hlen] at hk'; exact hk'
      have hkc : (readRun (State.empty dom) [] run)[k]? = some .crash := by
        rw [hpre k hk']
        cases hx : (readRun (State.empty dom) [] (run.take j))[k]? with
        | none => rw [hx] at hck; cases hck
        | some x =>
          rw [hx] at hck
          cases x <;> first | rfl | cases hck
      have hv'' : (readRun (State.empty dom) [] run)[v]? = some (.access h' e' a' d') := hv'
      have hj' : (readRun (State.empty dom) [] run)[j]? = some (.access h e a d) := hj
      exact ⟨k, hkc, hb_to_crash hvk (by rw [hv'']; rfl) hkc, hb_from_crash hkj hkc (by rw [hj']; rfl)⟩
    rw [hU, hS] at hP
    cases hP

/-- The reading of a code run that keeps A's guarantees satisfies every runtime axiom of B. -/
theorem reading_runtime {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom) run (Origin decl hw))
    (hg : RunGuarantees decl (State.empty dom) run) :
    Runtime (Execution.ofList (readRun (State.empty dom) [] run) dom) :=
  ⟨reading_disjoint dom hg.memorySafe, reading_freshGen _ run dom,
    reading_readsFrom horig hg.memorySafe (reading_hb_forward horig hg),
    reading_coherent hg.memorySafe (reading_hb_forward horig hg) (reading_freshGen _ run dom),
    reading_lockExclusive hg.lockDiscipline dom,
    reading_fresh hg.memorySafe (reading_hb_forward horig hg) (reading_freshGen _ run dom),
    reading_crashTotal _ dom, reading_waitsOrdered dom run,
    reading_lockFifo horig hg.lockDiscipline (reading_hb_forward horig hg),
    reading_scOrder (decl := decl) (hw := hw) (reading_hb_forward horig hg), reading_joinEnded horig⟩

end Gabbro.Core.AB
