module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneFirstB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Transfer.TransferB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.PhaseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Progress over machine B at the session body (assignment K3-W5b r2, task 2;
  the `ProgressF1B` pattern of W1e): every execution extends, by appending the
  events its thread still owes and the next send, to an execution in which
  context `0` advances by that send, with no crash, fault or register fault in
  the appendage; and the first appended event is always an action or a touch of
  context `0`, so context `0` is enabled at every execution. At a take, the
  appended execution either has a crash after every answer on the wire's
  question or has a latest crash-free answer to consume.
  -/

/-- The take mode of the event list of an execution of a session text, in the
    two-disjunct form the first-event provider needs: either every answer on
    the wire's question is followed by a crash, or a latest crash-free answer
    exists (a maximal witness, by `exists_maximal_le`). -/
theorem sess_takeModeB_two {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} (hc : hw.cpuFaults = false) {y : Execution} (hyE : M.execsB txt hw y) :
    (∀ (j : Nat) (msg : Message), (evList y)[j]? = some (Ev.recv 0 msg) →
        msg.qid = 0 → ∃ k, j < k ∧ (evList y)[k]? = some Ev.crash) ∨
      ∃ (j : Nat) (msg : Message), (evList y)[j]? = some (Ev.recv 0 msg) ∧
        msg.qid = 0 ∧
        msg.label = 0 ∧ msg.payload < 2 ^ 64 ∧ (∀ k, j < k → (evList y)[k]? ≠ some Ev.crash) ∧
        ∀ (j' : Nat) (msg' : Message), (evList y)[j']? = some (Ev.recv 0 msg') →
          msg'.qid = 0 → (∃ k, j' < k ∧ (evList y)[k]? = some Ev.crash) ∨ j' ≤ j := by
  by_cases hleft : ∀ (j : Nat) (msg : Message), (evList y)[j]? = some (Ev.recv 0 msg) →
      msg.qid = 0 → ∃ k, j < k ∧ (evList y)[k]? = some Ev.crash
  · exact Or.inl hleft
  · refine Or.inr ?_
    push_neg at hleft
    obtain ⟨j0, msg0, hj0, hqid0, hnc0⟩ := hleft
    have hlabpay : ∀ (j : Nat) (msg : Message), (evList y)[j]? = some (Ev.recv 0 msg) →
        msg.label = 0 ∧ msg.payload < 2 ^ 64 := by
      intro j msg hj
      have hmem : Ev.recv 0 msg ∈ evList y := List.mem_of_getElem? hj
      have hform := sessBform_evList F hc hyE _ hmem
      rcases hform with hcase | ⟨v, hcase, -⟩ | ⟨d, rd, hcase⟩ | ⟨cell, w, hcase⟩ |
        ⟨m2, hcase, hlab, hpay⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ |
        ⟨l, v2, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩
      · cases hcase
      · cases hcase
      · cases hcase
      · cases hcase
      · simp only [Ev.recv.injEq] at hcase
        obtain ⟨-, rfl⟩ := hcase
        exact ⟨hlab, hpay⟩
      · cases hcase
      · cases hcase
      · cases hcase
      · cases hcase
      · cases hcase
      · cases hcase
    obtain ⟨lab0, pay0⟩ := hlabpay j0 msg0 hj0
    have hP0 : ∃ j, (∃ msg, (evList y)[j]? = some (Ev.recv 0 msg) ∧ msg.qid = 0 ∧
        msg.label = 0 ∧ msg.payload < 2 ^ 64 ∧
        (∀ k, j < k → (evList y)[k]? ≠ some Ev.crash)) ∧ j ≤ (evList y).length :=
      ⟨j0, ⟨msg0, hj0, hqid0, lab0, pay0, fun k hk hkcrash => hnc0 k hk hkcrash⟩,
        Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj0).choose⟩
    have hPb : ∀ j, (∃ msg, (evList y)[j]? = some (Ev.recv 0 msg) ∧ msg.qid = 0 ∧
        msg.label = 0 ∧ msg.payload < 2 ^ 64 ∧
        (∀ k, j < k → (evList y)[k]? ≠ some Ev.crash)) → j ≤ (evList y).length :=
      fun j hj => Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj.choose_spec.1).choose
    obtain ⟨j, ⟨msg, hjEv, hqid, hlab, hpay, hnc⟩, hmax⟩ :=
      exists_maximal_le hP0 hPb
    refine ⟨j, msg, hjEv, hqid, hlab, hpay, hnc, fun j' msg' hj' hqid' => ?_⟩
    by_cases hc' : ∃ k, j' < k ∧ (evList y)[k]? = some Ev.crash
    · exact Or.inl hc'
    · refine Or.inr ?_
      obtain ⟨hlab', hpay'⟩ := hlabpay j' msg' hj'
      exact hmax j' ⟨msg', hj', hqid', hlab', hpay',
        fun k hk hkcrash => hc' ⟨k, hk, hkcrash⟩⟩

/-- Context `0` is enabled at every execution of a session text. -/
theorem sess_enabledB {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} (hc : hw.cpuFaults = false) (y : Execution) (hyE : M.execsB txt hw y) :
    EnabledB (M.execsB txt hw) y 0 := by
  have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
  have hth0 : Thread y (M.code txt) hw 0 (TCtl.init (M.code txt) 0) evs0 :=
    (hres0.1 (F.outsideF 0)).1
  have hL : ∀ e ∈ evList y, SessBEventForm base e := sessBform_evList F hc hyE
  have hdone : ∀ {t : TCtl}, SessBInv base t → ∃ tu tail, CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
        (M.code txt) hw 0 tu (idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧
      (∃ e, tail = [e] ∧ e.ctx = 0 ∧ (e.acts = true ∨ ∃ cell w, e = Ev.touch 0 cell w)) := by
    intro t ht
    obtain ⟨tu, e, hrel, hth, hform, hctx, hact⟩ :=
      sess_thread_done_append_first F hL (sess_takeModeB_two F hc hyE) ht
    exact ⟨tu, [e], hrel, hth, fun e' he' => by
      simp only [List.mem_singleton] at he'
      subst he'
      exact hform, List.cons_ne_nil _ _, ⟨e, rfl, hctx, hact⟩⟩
  obtain ⟨tu, tail, hrel, hth, hforms, -, ⟨e, rfl, hctx, hact⟩⟩ :=
    sess_thread_transfer_append F hc hyE hdone hth0 (sessBInv_init F 0)
      (fun p hp => (hEvOf0.2.1 p hp).1)
  have htu : tu = TCtl.init (M.code txt) 0 := ctrlRel_init hrel
  rw [htu] at hth
  have hnoc : ∀ e' ∈ [e], e' ≠ Ev.crash := by
    intro e' he' hcrash
    simp only [List.mem_singleton] at he'
    subst he'
    have hform := hforms e' (List.mem_singleton_self _)
    rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ |
      ⟨m, rfl, -, -⟩ <;> cases hcrash
  obtain ⟨hzE, hExt, -, hSize⟩ :=
    sess_execsB_append F hc hyE hforms hnoc hEvOf0 hth
  refine ⟨Execution.ofList (evList y ++ [e]) (M.initDom txt) none, e, hzE, hExt,
    by rw [hSize]; simp only [List.length_singleton], ?_, hctx, hact⟩
  have hev : (evList y ++ [e])[(evList y).length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hlen : (evList y).length = y.size := length_evList hyE.1.1
  rw [← hlen]
  exact hev

/-- The finite part of progress over B at a session text, in the form of the
    first conjunct of `ProgressesB`. -/
theorem sess_progressesB_finite {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} (hc : hw.cpuFaults = false) :
    ∀ x, M.execsB txt hw x → ∀ c, ((M.decl txt).outside c || deviceCtx txt c) = false →
      x.StartedThisStart c → ∀ y, M.execsB txt hw y → x.Extends y →
      (∀ i, x.size ≤ i → y.event i ≠ some .crash) → y.NotEnded c →
      y.WaitingB (M.code txt) hw (deviceCtx txt) c ∨
      ∃ z, M.execsB txt hw z ∧ y.Extends z ∧
        (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
          (∀ l v, z.event i ≠ some (.fault l v)) ∧
          ∀ c' pc r v hh, z.event i ≠ some (.glitch c' pc r v hh)) ∧
        ∃ i, y.size ≤ i ∧ z.AdvancesIn
          (fun d => ((M.decl txt).outside d || deviceCtx txt d) && !(deviceCtx txt d)) c i := by
  intro x hx c _ hstarted y hyE _ _ _
  rcases hstarted with rfl | ⟨i, c0, d, hi, -⟩
  · have hctxs := hyE.1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨evs0, hEvOf0, hres0⟩ := hctxs 0
    have hth0 : Thread y (M.code txt) hw 0 (TCtl.init (M.code txt) 0) evs0 :=
      (hres0.1 (F.outsideF 0)).1
    have hL : ∀ e ∈ evList y, SessBEventForm base e := sessBform_evList F hc hyE
    have hdone : ∀ {t : TCtl}, SessBInv base t → ∃ tu tail, CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
          (M.code txt) hw 0 tu (idxList (evList y).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧
        (∃ (k : Nat) (v : Nat), tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧
          v < 2 ^ 64) := by
      intro t ht
      obtain ⟨tu, tail, hrel, hth, hforms, hsend⟩ :=
        sess_thread_done_append_send F hL (Or.inr (Or.inr trivial)) ht
      have hsend' := hsend
      obtain ⟨k, v, hk, -⟩ := hsend
      have hne : tail ≠ [] := by
        intro hnil
        subst hnil
        simp only [List.getElem?_nil] at hk
        cases hk
      exact ⟨tu, tail, hrel, hth, hforms, hne, hsend'⟩
    obtain ⟨tu, tail, hrel, hth, hforms, -, hsend⟩ :=
      sess_thread_transfer_append F hc hyE hdone hth0 (sessBInv_init F 0)
        (fun p hp => (hEvOf0.2.1 p hp).1)
    have htu : tu = TCtl.init (M.code txt) 0 := ctrlRel_init hrel
    rw [htu] at hth
    obtain ⟨k, v, hk, -⟩ := hsend
    have hnoc : ∀ e ∈ tail, e ≠ Ev.crash := by
      intro e he hcrash
      have hform := hforms e he
      rcases hform with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ <;> cases hcrash
    obtain ⟨hzE, hExt, hNoBad, -⟩ :=
      sess_execsB_append F hc hyE hforms hnoc hEvOf0 hth
    have hlen : (evList y).length = y.size := length_evList hyE.1.1
    have hevSend : (Execution.ofList (evList y ++ tail) (M.initDom txt) none).event
        ((evList y).length + k) = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) := by
      rw [ofList_event, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hk
    refine Or.inr ⟨Execution.ofList (evList y ++ tail) (M.initDom txt) none, hzE, hExt,
      hNoBad, (evList y).length + k, by rw [hlen]; exact Nat.le_add_right _ _, ?_⟩
    refine ⟨Ev.send 0 ⟨0, 0, v⟩ 0 false none, hevSend, rfl, rfl, ?_⟩
    intro d hh hcase
    rcases hcase with ⟨a, shp, hg⟩ | ⟨shp, hg⟩ <;> simp only [reduceCtorEq] at hg
  · have hform := sess_b_class F hc hx i (.spawn c0 c d) hi
    rcases hform with hcase | ⟨v, hcase, -⟩ | ⟨d2, rd, hcase⟩ | ⟨cell, w, hcase⟩ |
      ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ |
      ⟨l, v2, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;> cases hcase

/-- A fair event of context `0` at a session text is the send, the ask, its
    tick or its touch. -/
theorem sess_fair_event_form {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} (hc : hw.cpuFaults = false) {y : Execution} (hyE : M.execsB txt hw y)
    {i : Nat} {e : Ev} (hi : y.event i = some e)
    (hfair : e.acts = true ∨ ∃ cell w, e = .touch 0 cell w) :
    (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨ e = .ask 0 0 ∨
      (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) := by
  have hform := sess_b_class F hc hyE i e hi
  rcases hform with rfl | ⟨v, rfl, hv⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨v, rfl, hv⟩
  · exact Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))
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
    · have hfalse : (Ev.fault l v).acts = false := rfl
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
    · have hfalse : (Ev.drainDev l).acts = false := rfl
      rw [hact] at hfalse
      cases hfalse
    · cases hh

end Gabbro.Core.Goal.M1.Session
