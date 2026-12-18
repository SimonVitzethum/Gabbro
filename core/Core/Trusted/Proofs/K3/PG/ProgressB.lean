module

public import Core.Trusted.Proofs.K3.PG.AssemblyB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The finite part of progress over machine B for `p0` and enabledness (assignment K3-PG):
  every execution extends, by appending the events its thread still owes and the next send,
  to an execution in which context `0` advances by that send, with no crash, fault or
  register fault in the appendage; and the first appended event is always an action or a
  touch of context `0`, so context `0` is enabled at every execution.
-/

/-- Context `0` is enabled at every execution of `p0`. -/
theorem k3_enabledB {h : Hw} (hrows : M0.rowsHold p0 h) (hcpu : h.cpuFaults = false)
    (y : Execution) (hyE : M0.execsB p0 h y) : EnabledB (M0.execsB p0 h) y 0 := by
  have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
  have hth0 : Thread y (M0.code p0) h 0 (TCtl.init (M0.code p0) 0) evs0 :=
    (hres0.1 (p0_declAt.1 0)).1
  obtain ⟨tu, tail, hrel, hth, hforms, -, hhead, hnoc⟩ :=
    thread_transfer_append hrows hcpu hyE false hth0 (bInvD_init h 0)
      (fun p hp => (hEvOf0.2.1 p hp).1)
  have htu : tu = TCtl.init (M0.code p0) 0 := ctrlRel_init hrel
  rw [htu] at hth
  obtain ⟨e, rfl, hctx, hact⟩ := hhead rfl
  obtain ⟨hzE, hExt, -, hSize⟩ := execsB_append hrows hyE hforms hnoc hEvOf0 hth
  refine ⟨Execution.ofList (evList y ++ [e]) (M0.initDom p0) none, e, hzE, hExt,
    by rw [hSize]; simp only [List.length_singleton], ?_, hctx, hact⟩
  have hev : (evList y ++ [e])[(evList y).length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hlen : (evList y).length = y.size := length_evList hyE.1.1
  rw [← hlen]
  exact hev

/-- The finite part of progress over B for `p0`, in the form of the first conjunct of
    `ProgressesB`: every execution extends to one in which context `0` advances by a send,
    with no crash, fault or register fault in the appendage. -/
theorem k3_progressesB_finite {h : Hw} (hrows : M0.rowsHold p0 h) (hcpu : h.cpuFaults = false) :
    ∀ x, M0.execsB p0 h x → ∀ c, ((M0.decl p0).outside c || deviceCtx p0 c) = false →
      x.StartedThisStart c → ∀ y, M0.execsB p0 h y → x.Extends y →
      (∀ i, x.size ≤ i → y.event i ≠ some .crash) → y.NotEnded c →
      y.WaitingB (M0.code p0) h (deviceCtx p0) c ∨
      ∃ z, M0.execsB p0 h z ∧ y.Extends z ∧
        (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
          (∀ l v, z.event i ≠ some (.fault l v)) ∧
          ∀ c' pc r v hh, z.event i ≠ some (.glitch c' pc r v hh)) ∧
        ∃ i, y.size ≤ i ∧ z.AdvancesIn
          (fun d => ((M0.decl p0).outside d || deviceCtx p0 d) && !(deviceCtx p0 d)) c i := by
  intro x hx c _ hstarted y hyE _ _ _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
    have hth0 : Thread y (M0.code p0) h 0 (TCtl.init (M0.code p0) 0) evs0 :=
      (hres0.1 (p0_declAt.1 0)).1
    obtain ⟨tu, tail, hrel, hth, hforms, hsend, -, hnoc⟩ :=
      thread_transfer_append hrows hcpu hyE true hth0 (bInvD_init h 0)
        (fun p hp => (hEvOf0.2.1 p hp).1)
    have htu : tu = TCtl.init (M0.code p0) 0 := ctrlRel_init hrel
    rw [htu] at hth
    obtain ⟨k, hk⟩ := hsend rfl
    obtain ⟨hzE, hExt, hNoBad, hSize⟩ := execsB_append hrows hyE hforms hnoc hEvOf0 hth
    have hlen : (evList y).length = y.size := length_evList hyE.1.1
    have hevSend : (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).event
        ((evList y).length + k) = some sendEvN := by
      rw [ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hk
    refine Or.inr ⟨Execution.ofList (evList y ++ tail) (M0.initDom p0) none, hzE, hExt,
      hNoBad, (evList y).length + k, by rw [hlen]; exact Nat.le_add_right _ _, ?_⟩
    refine ⟨sendEvN, hevSend, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [sendEvN, reduceCtorEq] at hg
  · exact (bform_not_spawn (b_class hrows hx i (.spawn c0 c d) hi) rfl).elim

end Gabbro.Core.Goal
