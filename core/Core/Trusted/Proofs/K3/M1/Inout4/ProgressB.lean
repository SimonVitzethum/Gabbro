module

public import Core.Trusted.Proofs.K3.M1.Inout4.AfterB
public import Core.Trusted.Proofs.K3.M1.Inout4.AssemblyB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Enabledness and the finite part of progress over machine B at the ask-once
  family (assignment K3-W2b r4): context `0` is enabled at every execution, and
  every execution extends to one in which it sends, with no crash, fault or
  register fault in the appendage.
-/

/-- A chain step adding the send is an advance of context `0`. -/
theorem inout_advances_of_chain_send {xs : Nat → Execution} {outside : Ctx → Bool}
    {v m : Nat}
    (hm : chainEvent xs m = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none)) :
    (xs (m + 1)).AdvancesIn outside 0 (xs m).size := by
  refine ⟨Ev.send 0 ⟨0, 0, v⟩ 0 false none, hm, rfl, rfl, ?_⟩
  intro d hh hcase
  rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> cases hg

/-- A fair event of context `0` at the ask-once family that is not the send is its
    ask, its tick or its touch. -/
theorem inout_fair_event_tt {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    {y : Execution} (hyE : M.execsB txt h y) {i : Nat} {e : Ev}
    (hi : y.event i = some e)
    (hnotsend : ¬ ∃ v, e = Ev.send 0 ⟨0, 0, v⟩ 0 false none)
    (hfair : e.acts = true ∨ ∃ cell w, e = .touch 0 cell w) :
    (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨ e = .ask 0 0 := by
  have hform := b_class_inout F hrows hyE i e hi
  rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l', rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact (hnotsend ⟨v, rfl⟩).elim
  · exact Or.inl ⟨dd, _rd, rfl⟩
  · exact Or.inr (Or.inl ⟨cell, w, rfl⟩)
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.recv 0 m).acts = false := rfl
      rw [hfalse] at hact
      cases hact
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.crash).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.spec 0 pc n cell w sc ds).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.noise cell w).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.writeBack l).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh
  · rcases hfair with hact | ⟨cell, w, hh⟩
    · have hfalse : (Ev.drainDev l').acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh

/-- Context `0` is enabled at every execution of the ask-once family. -/
theorem inout_enabledB {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) (y : Execution) (hyE : M.execsB txt h y) :
    EnabledB (M.execsB txt h) y 0 := by
  have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
  have hth0 : Thread y (M.code txt) h 0 (TCtl.init (M.code txt) 0) evs0 :=
    (hres0.1 (F.outsideF 0)).1
  obtain ⟨tu, tail, hrel, hth, hforms, -, hhead, hnoc⟩ :=
    inout_thread_transfer_append F hrows hcpu hyE false hth0 (bInv_init_inout F 0)
      (fun p hp => (hEvOf0.2.1 p hp).1)
  have htu : tu = TCtl.init (M.code txt) 0 := ctrlRel_init hrel
  rw [htu] at hth
  obtain ⟨e, rfl, hctx, hact⟩ := hhead rfl
  obtain ⟨hzE, hExt, -, hSize⟩ :=
    inout_execsB_append F hrows hyE hforms hnoc hEvOf0 hth
  refine ⟨Execution.ofList (evList y ++ [e]) (M.initDom txt) none, e, hzE, hExt,
    by rw [hSize]; simp only [List.length_singleton], ?_, hctx, hact⟩
  have hev : (evList y ++ [e])[(evList y).length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hlen : (evList y).length = y.size := length_evList hyE.1.1
  rw [← hlen]
  exact hev

/-- The finite part of progress over B at the ask-once family, in the form of the
    first conjunct of `ProgressesB`. -/
theorem inout_progressesB_finite {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h)
    (hcpu : h.cpuFaults = false) :
    ∀ x, M.execsB txt h x → ∀ c, ((M.decl txt).outside c || deviceCtx txt c) = false →
      x.StartedThisStart c → ∀ y, M.execsB txt h y → x.Extends y →
      (∀ i, x.size ≤ i → y.event i ≠ some .crash) → y.NotEnded c →
      y.WaitingB (M.code txt) h (deviceCtx txt) c ∨
      ∃ z, M.execsB txt h z ∧ y.Extends z ∧
        (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
          (∀ l v, z.event i ≠ some (.fault l v)) ∧
          ∀ c' pc r v hh, z.event i ≠ some (.glitch c' pc r v hh)) ∧
        ∃ i, y.size ≤ i ∧ z.AdvancesIn
          (fun d => ((M.decl txt).outside d || deviceCtx txt d) && !(deviceCtx txt d))
          c i := by
  intro x hx c _ hstarted y hyE _ _ _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
    have hth0 : Thread y (M.code txt) h 0 (TCtl.init (M.code txt) 0) evs0 :=
      (hres0.1 (F.outsideF 0)).1
    obtain ⟨tu, tail, hrel, hth, hforms, hsend, -, hnoc⟩ :=
      inout_thread_transfer_append F hrows hcpu hyE true hth0 (bInv_init_inout F 0)
        (fun p hp => (hEvOf0.2.1 p hp).1)
    have htu : tu = TCtl.init (M.code txt) 0 := ctrlRel_init hrel
    rw [htu] at hth
    obtain ⟨k, v, hk, hv⟩ := hsend rfl
    obtain ⟨hzE, hExt, hNoBad, hSize⟩ :=
      inout_execsB_append F hrows hyE hforms hnoc hEvOf0 hth
    have hlen : (evList y).length = y.size := length_evList hyE.1.1
    have hevSend : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
        ((evList y).length + k) = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) := by
      rw [ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hk
    refine Or.inr ⟨Execution.ofList (evList y ++ tail) (M.initDom txt) none, hzE, hExt,
      hNoBad, (evList y).length + k, by rw [hlen]; exact Nat.le_add_right _ _, ?_⟩
    refine ⟨Ev.send 0 ⟨0, 0, v⟩ 0 false none, hevSend, rfl, rfl, fun d hh hcase => ?_⟩
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> cases hg
  · exact (bformInout_not_spawn (b_class_inout F hrows hx i (.spawn c0 c d) hi)
      rfl).elim


end Gabbro.Core.Goal.M1.Inout
