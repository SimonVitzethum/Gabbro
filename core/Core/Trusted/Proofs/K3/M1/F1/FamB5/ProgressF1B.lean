module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.AssemblyF1B

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  The finite part of progress over machine B at a family program and enabledness
  (assignment K3-W1e): every execution extends, by appending the events its thread
  still owes and the next send, to an execution in which context `0` advances by that
  send, with no crash, fault or register fault in the appendage; and the first appended
  event is always an action or a touch of context `0`, so context `0` is enabled at
  every execution. The `p0` original is `Proofs/K3/PG/ProgressB.lean`.
  -/

/-- Context `0` is enabled at every execution of a family program. -/
theorem f1_enabledB {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdom0 : (M.initDom p) 0 = 0)
    (hdurable : durableOfText p = none) {h : Hw} (hcpu : h.cpuFaults = false)
    (y : Execution) (hyE : M.execsB p h y) : EnabledB (M.execsB p h) y 0 := by
  have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
  have hth0 : Thread y (M.code p) h 0 (TCtl.init (M.code p) 0) evs0 :=
    (hres0.1 (hout 0)).1
  obtain ⟨tu, tail, hrel, hth, hforms, -, hhead, hnoc⟩ :=
    f1_thread_transfer_append hInstrF hInstr hentry hout hlabel hdom0 hcpu hyE false hth0
      (f1BInv_init hentry 0) (fun p hp => (hEvOf0.2.1 p hp).1)
  have htu : tu = TCtl.init (M.code p) 0 := ctrlRel_init hrel
  rw [htu] at hth
  obtain ⟨e, rfl, hctx, hact⟩ := hhead rfl
  obtain ⟨hzE, hExt, -, hSize⟩ :=
    f1_execsB_append hInstr hentry hout hlabel hdurable hcpu hyE hforms hnoc hEvOf0 hth
  refine ⟨Execution.ofList (evList y ++ [e]) (M.initDom p) none, e, hzE, hExt,
    by rw [hSize]; simp only [List.length_singleton], ?_, hctx, hact⟩
  have hev : (evList y ++ [e])[(evList y).length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hlen : (evList y).length = y.size := length_evList hyE.1.1
  rw [← hlen]
  exact hev

/-- The finite part of progress over B at a family program, in the form of the first
    conjunct of `ProgressesB`. -/
theorem f1_progressesB_finite {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdom0 : (M.initDom p) 0 = 0)
    (hdurable : durableOfText p = none) {h : Hw} (hcpu : h.cpuFaults = false) :
    ∀ x, M.execsB p h x → ∀ c, ((M.decl p).outside c || deviceCtx p c) = false →
      x.StartedThisStart c → ∀ y, M.execsB p h y → x.Extends y →
      (∀ i, x.size ≤ i → y.event i ≠ some .crash) → y.NotEnded c →
      y.WaitingB (M.code p) h (deviceCtx p) c ∨
      ∃ z, M.execsB p h z ∧ y.Extends z ∧
        (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
          (∀ l v, z.event i ≠ some (.fault l v)) ∧
          ∀ c' pc r v hh, z.event i ≠ some (.glitch c' pc r v hh)) ∧
        ∃ i, y.size ≤ i ∧ z.AdvancesIn
          (fun d => ((M.decl p).outside d || deviceCtx p d) && !(deviceCtx p d)) c i := by
  intro x hx c _ hstarted y hyE _ _ _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
    have hth0 : Thread y (M.code p) h 0 (TCtl.init (M.code p) 0) evs0 :=
      (hres0.1 (hout 0)).1
    obtain ⟨tu, tail, hrel, hth, hforms, hsend, -, hnoc⟩ :=
      f1_thread_transfer_append hInstrF hInstr hentry hout hlabel hdom0 hcpu hyE true hth0
        (f1BInv_init hentry 0) (fun p hp => (hEvOf0.2.1 p hp).1)
    have htu : tu = TCtl.init (M.code p) 0 := ctrlRel_init hrel
    rw [htu] at hth
    obtain ⟨k, hk⟩ := hsend rfl
    obtain ⟨hzE, hExt, hNoBad, hSize⟩ :=
      f1_execsB_append hInstr hentry hout hlabel hdurable hcpu hyE hforms hnoc hEvOf0 hth
    have hlen : (evList y).length = y.size := length_evList hyE.1.1
    have hevSend : (Execution.ofList (evList y ++ tail) (M.initDom p) none).event
        ((evList y).length + k) = some (f1SendEv lbl ch) := by
      rw [ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hk
    refine Or.inr ⟨Execution.ofList (evList y ++ tail) (M.initDom p) none, hzE, hExt,
      hNoBad, (evList y).length + k, by rw [hlen]; exact Nat.le_add_right _ _, ?_⟩
    refine ⟨f1SendEv lbl ch, hevSend, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [f1SendEv, reduceCtorEq] at hg
  · exact (f1B_not_spawn (f1_b_class hInstr hentry hout hlabel hcpu hx i (.spawn c0 c d) hi) rfl).elim

end Gabbro.Core.Goal.M1.FamB5
