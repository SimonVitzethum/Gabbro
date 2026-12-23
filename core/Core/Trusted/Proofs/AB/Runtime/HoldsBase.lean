module

public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Runtime.Fifo
public import Core.Trusted.Proofs.AB.Runtime.Waits

/-
  Forwards happens-before, waits and lock order in the reading, split out of `Holds` for size.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- The happens-before order of the reading of a code run that keeps A's guarantees goes forward. -/
theorem reading_hb_forward {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) (hg : RunGuarantees decl (State.empty dom dR) run hw)
    (hcoh : hw.dmaCoherent = true) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom)
    (reading_sw_forward (dR := dR) dom horig rfl hg.confinement hg.outsideCleared (hg.faithful hcoh)) hb

/-- The waits for one lock in the reading are ordered by their hand-over. -/
theorem reading_waitsOrdered (dom : Ctx → Domain) (run : Run) :
    ∀ i j c c' l, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i = some (.lockWait c l) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.lockWait c' l) → i ≠ j →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j ∨
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) j i := by
  intro i j c c' l hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Hb.sw (Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, c', l, hi, hj⟩))))))⟩)))
  · exact Or.inr (Hb.sw (Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c', c, l, hj, hi⟩))))))⟩)))

/-- In the reading, no later waiter takes a lock first. -/
theorem reading_lockFifo {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) (hld : LockDiscipline (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j) :
    ∀ w₁ w₂ a₂ c₁ c₂ l r₂,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event w₁ = some (.lockWait c₁ l) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event w₂ = some (.lockWait c₂ l) → c₁ ≠ c₂ →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w₁ w₂ →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event a₂ = some (.lockAcquire c₂ l r₂) →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w₂ a₂ →
      ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween w₁ a₂ →
      ∃ a₁ r₁, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event a₁ = some (.lockAcquire c₁ l r₁) ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) w₁ a₁ ∧
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) a₁ a₂ := by
  intro w₁ w₂ a₂ c₁ c₂ l r₂ hw₁ hw₂ _ h12 ha₂ h2a hcb
  have i12 := hfwd _ _ h12
  have i2a := hfwd _ _ h2a
  obtain ⟨hk1, he1⟩ := reading_at (hw₁ : (readRun (State.empty dom dR) [] run)[w₁]? = _)
  obtain ⟨hk2, he2⟩ := reading_at (hw₂ : (readRun (State.empty dom dR) [] run)[w₂]? = _)
  obtain ⟨hka, hea⟩ := reading_at (ha₂ : (readRun (State.empty dom dR) [] run)[a₂]? = _)
  have rw₁ : run[w₁]? = some (.lockWait c₁ l) := by
    rw [List.getElem?_eq_getElem hk1, readStep_lockWait_inv he1.symm]
  have rw₂ : run[w₂]? = some (.lockWait c₂ l) := by
    rw [List.getElem?_eq_getElem hk2, readStep_lockWait_inv he2.symm]
  have ra₂ : run[a₂]? = some (.lockAcquire c₂ l r₂) := by
    rw [List.getElem?_eq_getElem hka, readStep_lockAcquire_inv hea.symm]
  have hnc : ∀ k, w₁ < k → k < a₂ → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm := by
    intro k h1 h2
    constructor
    · intro hk
      apply hcb
      have hX : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
        rw [reading_at_step hk]
        rfl
      have hw₁' : (readRun (State.empty dom dR) [] run)[w₁]? = some (.lockWait c₁ l) := hw₁
      have ha₂' : (readRun (State.empty dom dR) [] run)[a₂]? = some (.lockAcquire c₂ l r₂) := ha₂
      exact ⟨k, Or.inl hX, hb_to_crash h1 (by rw [hw₁']; rfl) hX, hb_from_crash h2 hX (by rw [ha₂']; rfl)⟩
    · intro hk
      apply hcb
      have hX : (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
        rw [reading_at_step hk]
        rfl
      have hw₁' : (readRun (State.empty dom dR) [] run)[w₁]? = some (.lockWait c₁ l) := hw₁
      have ha₂' : (readRun (State.empty dom dR) [] run)[a₂]? = some (.lockAcquire c₂ l r₂) := ha₂
      exact ⟨k, Or.inr hX, hb_to_crashWarm h1 (by rw [hw₁']; rfl) hX,
        hb_from_crashWarm h2 hX (by rw [ha₂']; rfl)⟩
  obtain ⟨a₁, r₁, h1, h2, ha₁⟩ := fifo_run horig hres rw₁ rw₂ i12 ra₂ i2a hnc
  have hXa₁ : (readRun (State.empty dom dR) [] run)[a₁]? = some (.lockAcquire c₁ l r₁) := by
    rw [reading_at_step ha₁]
    rfl
  refine ⟨a₁, r₁, hXa₁, Hb.po ⟨h1, _, _, hw₁, hXa₁, rfl, rfl, rfl⟩, ?_⟩
  have hl1 : a₁ < run.length := by omega
  have hheld : (stAt dom dR run (a₁ + 1)).locks l = some (c₁, r₁) := by
    rw [stAt_succ hl1, get_of_some ha₁ hl1]
    exact apply_acquire_locks _ _ _ _
  have hfree : (stAt dom dR run a₂).locks l = none := by
    have hd := allSteps_at hld hka
    rw [get_of_some ra₂ hka] at hd
    exact hd.2.1
  have hex : ∃ k, a₁ < k ∧ k ≤ a₂ - 1 ∧ ∃ r, run[k]? = some r ∧ isLockOp l r = true := by
    apply Classical.byContradiction
    intro hno
    have hst := locks_stable (State.empty dom dR) run l (a₁ + 1) hres (a₂ - (a₁ + 1)) (by omega) (fun k hk h1' h2' => by
      cases hop : isLockOp l run[k]
      · rfl
      · exact absurd ⟨k, by omega, by omega, run[k], List.getElem?_eq_getElem hk, hop⟩ hno)
    rw [show a₁ + 1 + (a₂ - (a₁ + 1)) = a₂ by omega] at hst
    have h1' : (stAt dom dR run a₂).locks l = some (c₁, r₁) := hst.trans hheld
    rw [hfree] at h1'
    cases h1'
  obtain ⟨t, ht1, ht2, ⟨r, hr, hop⟩, hfirst⟩ := exists_first _ a₁ (a₂ - 1) hex
  have htl : t < run.length := by omega
  have hlocks : (stAt dom dR run t).locks l = some (c₁, r₁) := by
    have hst := locks_stable (State.empty dom dR) run l (a₁ + 1) hres (t - (a₁ + 1)) (by omega) (fun k hk h1' h2' => by
      cases hop' : isLockOp l run[k]
      · rfl
      · exact absurd ⟨run[k], List.getElem?_eq_getElem hk, hop'⟩ (hfirst k (by omega) (by omega)))
    rw [show a₁ + 1 + (t - (a₁ + 1)) = t by omega] at hst
    exact hst.trans hheld
  have hdt := allSteps_at hld htl
  rw [get_of_some hr htl] at hdt
  rcases isLockOp_true hop with ⟨c, rank, hra⟩ | ⟨c, hrr⟩ | hrc | hcrw
  · rw [hra] at hdt
    have hd2 : (stAt dom dR run t).locks l = none := hdt.2.1
    rw [hlocks] at hd2
    cases hd2
  · rw [hrr] at hdt hr
    obtain ⟨rr, hrr'⟩ := hdt
    have hrr2 : (stAt dom dR run t).locks l = some (c, rr) := hrr'
    rw [hlocks] at hrr2
    have hcc : c₁ = c := (Prod.mk.inj (Option.some.inj hrr2)).1
    subst hcc
    have hXt : (readRun (State.empty dom dR) [] run)[t]? = some (.lockRelease c₁ l) := by
      rw [reading_at_step hr]
      rfl
    exact Hb.trans (Hb.po ⟨ht1, _, _, hXa₁, hXt, rfl, rfl, rfl⟩)
      (release_before_acquire hld hres l dom (a₂ + 1) a₂ (Nat.lt_succ_self _) t c₁ c₂ r₂ (by omega) hr ra₂)
  · rw [hrc] at hr
    exact absurd hr (hnc t (by omega) (by omega)).1
  · rw [hcrw] at hr
    have hXt : (readRun (State.empty dom dR) [] run)[t]? = some (.crashWarm) := by
      rw [reading_at_step hr]
      rfl
    exact Hb.trans (hb_to_crashWarm ht1 (by simp only [hXa₁, Option.isSome_some]) hXt)
      (hb_from_crashWarm (by omega) hXt (by simp only [reading_at_step ra₂, Option.isSome_some]))

end Gabbro.Core.AB
