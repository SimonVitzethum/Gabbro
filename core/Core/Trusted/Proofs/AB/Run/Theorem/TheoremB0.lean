module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremCache
public import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremUnd
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremA

/- The reading facts of the remaining step kinds and forced exits (`reading_faults` on), split out of
   `AB.Run.TheoremUnd` so the three files stay below the size guard; `TheoremBounds` and `TheoremUnd`
   are imported here, so every name of the former `Theorem` stands behind this module. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A device drain in the reading comes from incoherent DMA hardware and takes the newest queued
    device write at its word, as A's queue gate requires. -/
theorem reading_drainDev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunFit decl hw dom dR run) :
    ∀ i l, (readX dom dR ua run).event i = some (.drainDev l) → hw.dmaCoherent = false ∧
      ∃ w h e, newestDevWriteAt (readX dom dR ua run).event l w i h e := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at hR.origin hk
  have hms := allSteps_at hR.guar.memorySafe hk
  cases hr : run[i] with
  | drainDev l' =>
    rw [hr] at ho hms he
    simp only [readStep, Option.some.injEq, Ev.drainDev.injEq] at he
    obtain ⟨c, v0, E, hmem, hlocE, _⟩ := hms
    obtain ⟨w, h, e, hev, -, hwr, hloc2, -, hlt2, hmax2, hnd2, hnc2, hnreset2⟩ :=
      pending_find_reading hR i hk.le l' c v0 E hmem hlocE
    have haliveKey : ∀ u, w < u → u ≤ i →
      identAlive (readX dom dR ua run).event l' h e w u = true := by
      intro u
      induction u with
      | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
      | succ u ih =>
        intro hu hu2
        by_cases huw : u = w
        · subst huw
          exact identAlive_posting hev
        · have hwu : w < u := by omega
          have ih' := ih hwu (by omega)
          have hult : u < i := by omega
          have hc1 := hnd2 u hwu hult
          have hc2 := hnc2 u hwu hult
          have hc3 := hnreset2.1 u hwu hult
          have hc4 := hnreset2.2 u hwu hult
          unfold identAlive at ih' ⊢
          rw [identState_succ]
          cases hevK : (readX dom dR ua run).event u with
          | none =>
            simp only [identStep, hevK]
            exact ih'
          | some x =>
            cases x with
            | devWrite h'' e'' =>
              by_cases hid : (decide (h'' = h) && e''.same e) = true
              · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                  decide_eq_false (show ¬u = w by omega), Bool.or_false]
                exact ih'
              · have hnf : (decide (h'' = h) && e''.same e) = false := by
                  rw [← Bool.not_eq_true]; exact hid
                simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                exact ih'
            | drainDevTo h'' e'' v' =>
              rcases hc4 h'' e'' v' with h1 | h1 | h1
              · exact absurd hevK h1
              · have hnf : (decide (h'' = h) && e''.same e) = false := by
                  rw [← Bool.not_eq_true]
                  intro htrue
                  rw [Bool.and_eq_true] at htrue
                  apply h1
                  refine ⟨?_, Event.same_eq htrue.2⟩
                  by_contra hc
                  rw [decide_eq_false hc] at htrue
                  cases htrue.1
                simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                exact ih'
              · unfold identAlive at h1
                rw [identState_succ] at h1
                exact h1
            | drainDev l'' =>
              by_cases hl'' : l'' = l'
              · subst hl''
                exact absurd hevK hc1
              · simp only [identStep, hevK, hl'', if_false]
                exact ih'
            | crash => exact absurd hevK hc2
            | resetDev d' => exact absurd hevK (hc3 d')
            | _ =>
              simp only [identStep, hevK]
              exact ih'
    rw [he]
    refine ⟨?_, w, h, e, hev, hwr, hloc2, hlt2,
      fun w' h' e' hw1 hw2 hev2 hww => hmax2 w' h' e' hw1 hw2 hev2 hww, hnd2, hnc2, hnreset2.1,
      haliveKey i hlt2 (Nat.le_refl i)⟩
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device write in the reading comes from incoherent DMA hardware. -/
theorem reading_devWrite {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i h e, (readX dom dR ua run).event i = some (.devWrite h e) →
      hw.dmaCoherent = false ∧ IsWord e.value := by
  intro i h e hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | devWrite c via ev =>
    rw [hr] at ho he
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · cases he
      exact ⟨ho.2.1, ho.2.2.2.2.2.2.2.2.1⟩
    · cases hT
  | _ => rw [hr] at he; cases he

/-- The identical-entry count over the events before `i` stays live from the segment facts. -/
theorem identAlive_take_of_hclear {dom : Ctx → Domain} {run : Run} {i w : Nat} {via : Cap} {e : Event}
    {hk : i < run.length}
    (hev : (readRun (State.empty dom dR) [] (run.take i))[w]? = some (.devWrite (toHandle via) e))
    (hclear : ∀ k, w < k → k < (readRun (State.empty dom dR) [] (run.take i)).length →
      (readRun (State.empty dom dR) [] (run.take i))[k]? ≠ some (.drainDev e.loc) ∧
      (readRun (State.empty dom dR) [] (run.take i))[k]? ≠ some .crash ∧
      (∀ d, (readRun (State.empty dom dR) [] (run.take i))[k]? ≠ some (.resetDev d)) ∧
      ∀ h' e' v, (readRun (State.empty dom dR) [] (run.take i))[k]? ≠ some (.drainDevTo h' e' v) ∨
        ¬(h' = toHandle via ∧ e' = e) ∨
        identAlive (fun j => (readRun (State.empty dom dR) [] (run.take i))[j]?) e.loc (toHandle via) e w (k + 1) = true) :
    ∀ u, w < u → u ≤ i →
      identAlive (fun j_1 => (readRun (State.empty dom dR) [] (run.take i))[j_1]?) e.loc (toHandle via) e w u = true := by
    intro u
    induction u with
    | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
    | succ u ih =>
      intro hu hu2
      by_cases huw : u = w
      · subst huw
        exact identAlive_posting hev
      · have hwu : w < u := by omega
        have ih' := ih hwu (by omega)
        have hult : u < i := by omega
        obtain ⟨hc1, hc2, hc3, hc4⟩ := hclear u hwu (by rw [readRun_take_length _ _ hk.le]; exact hult)
        unfold identAlive at ih' ⊢
        rw [identState_succ]
        cases hevK : (readRun (State.empty dom dR) [] (run.take i))[u]? with
        | none =>
          simp only [identStep, hevK]
          exact ih'
        | some x =>
          cases x with
          | devWrite h'' e'' =>
            by_cases hid : (decide (h'' = toHandle via) && e''.same e) = true
            · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                decide_eq_false (show ¬u = w by omega), Bool.or_false]
              exact ih'
            · have hnf : (decide (h'' = toHandle via) && e''.same e) = false := by
                rw [← Bool.not_eq_true]; exact hid
              simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
              exact ih'
          | drainDevTo h'' e'' v' =>
            rcases hc4 h'' e'' v' with h1 | h1 | h1
            · exact absurd hevK h1
            · have hnf : (decide (h'' = toHandle via) && e''.same e) = false := by
                rw [← Bool.not_eq_true]
                intro htrue
                rw [Bool.and_eq_true] at htrue
                apply h1
                refine ⟨?_, Event.same_eq htrue.2⟩
                by_contra hc
                rw [decide_eq_false hc] at htrue
                cases htrue.1
              simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
              exact ih'
            · unfold identAlive at h1
              rw [identState_succ] at h1
              exact h1
          | drainDev l'' =>
            by_cases hl'' : l'' = e.loc
            · subst hl''
              exact absurd hevK hc1
            · simp only [identStep, hevK, hl'', if_false]
              exact ih'
          | crash => exact absurd hevK hc2
          | resetDev d' => exact absurd hevK (hc3 d')
          | _ =>
            simp only [identStep, hevK]
            exact ih'

/-- A write-back of the cache in the reading comes from hardware that may crash. -/
theorem reading_writeBack {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR ua run).event i = some (.writeBack l) → hw.crashes = true ∨ hw.stableHw = false := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | writeBack l' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho
    · cases hT
  | _ => rw [hr] at he; cases he

end Gabbro.Core.AB
