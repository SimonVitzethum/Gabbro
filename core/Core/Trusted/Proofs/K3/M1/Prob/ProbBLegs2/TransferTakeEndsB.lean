module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.TakeNilEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The take step of the thread transfer for `p_ends` over B (assignment K3-W8,
  continuation r4), factored out of `TransferEndsB.lean`: rebuilding a silent
  take whose answer stands in the original execution, in the appended execution,
  where the take reads the same answer by happens-before agreement on the prefix.
-/

/-- The take-cons step of the transfer of a thread of `p_ends` under appending. -/
theorem thread_transfer_take_cons_ends {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) {y : Execution} (hyE : M.execsB p_ends h y)
    (hcrashfree : ∀ i, y.event i ≠ some .crash)
    {t t' : TCtl} {w : Nat} {e : Nat × Ev} {evs : List (Nat × Ev)}
    (ht : endsInvX y t) (hown : t.owed = none)
    (hinstr : (M.code p_ends).instr t.pc = some (.take 1 0))
    (hs : Silent y h.hash 0 (nextIndex y (e :: evs)) (t.atJoin (M.code p_ends).joinAt)
      (.take 1 0) t')
    (hev : ∀ p ∈ (e :: evs), y.event p.1 = some p.2)
    (ih : ∀ (ht' : endsInvX y {t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
        t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩})
      (hev' : ∀ p ∈ (e :: evs), y.event p.1 = some p.2)
      (hAsk' : (∃ j, y.event j = some (.ask 0 0)) ∨
        (({t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} : TCtl).pc = pEndsD.length ∧
        ({t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} : TCtl).owed = none)),
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel {t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
          t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends) h
          0 tu ((e :: evs) ++ idxList (evList y).length tail) ∧
        (∀ e' ∈ tail, endsTailForm e') ∧
        ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
          (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
          (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
          ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
        ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
          ∃ j, y.event j = some (.ask 0 0)) ∧
        (∀ e' ∈ tail, e' ≠ .crash))
    (hAskY : ∃ j, y.event j = some (.ask 0 0)) :
    ∃ (tu : TCtl) (tail : List Ev),
      CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends) h
        0 tu ((e :: evs) ++ idxList (evList y).length tail) ∧
      (∀ e' ∈ tail, endsTailForm e') ∧
      ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
        (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
        (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
        ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
      ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
        ∃ j, y.event j = some (.ask 0 0)) ∧
      (∀ e' ∈ tail, e' ≠ .crash) := by
  have hWF : y.WellFormed := hyE.1.1
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hHoffY⟩ := hyE.1
  have hclsY : ∀ i e, y.event i = some e → endsBEventForm e :=
    (pEnds_b_class hE hrows hyE).1
  have hL : ∀ e' ∈ evList y, endsBEventForm e' := by
    intro e' he
    obtain ⟨i, -, hi⟩ := mem_evList hWF he
    exact hclsY i e' hi
  have hInstrCases : ∀ pc i, (M.code p_ends).instr pc = some i →
      (pc = pEndsD.length ∧ i = .ask 0) ∨ (pc = pEndsD.length + 1 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 2 ∧ i = .msgPayload 2 1) ∨ (pc = pEndsD.length + 3 ∧ i = .branch 2 (pEndsD.length + 5)) ∨
      (pc = pEndsD.length + 4 ∧ i = .stop) ∨ (pc = pEndsD.length + 5 ∧ i = .take 1 0) ∨
      (pc = pEndsD.length + 6 ∧ i = .send 0 0 0 0 false none)
      ∨ (pc = pEndsD.length + 7 ∧ i = .jump (pEndsD.length + 5)) :=
    fun pc i hi => pEnds_instr_cases hE hi
  have hdomZ : ∀ {L tail : List Ev}, (∀ e' ∈ L, endsBEventForm e') →
      (∀ e' ∈ tail, endsTailForm e') → ∀ i,
      (Execution.ofList (L ++ tail) (M.initDom p_ends) none).DomainAt 0 i 0 :=
    fun hL' htail i => ends_append_domainAt_zero hL' htail i
  have hlt_of_event : ∀ {i : Nat} {e' : Ev}, y.event i = some e' → i < y.size :=
    fun hi => ends_event_lt_size hWF hi
  have hnlt : nextIndex y (e :: evs) < y.size :=
    hlt_of_event (hev _ List.mem_cons_self)
  have hsucc : endsInvX y {t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
      t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} :=
    endsInvX_silent hInstrCases ht hown hinstr hs
  obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
    ih hsucc hev (Or.inl hAskY)
  have hsilZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom p_ends) none)
      h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom p_ends)
        none) ((e :: evs) ++ idxList (evList y).length tail'))
      (t.atJoin (M.code p_ends).joinAt) (.take 1 0) t' := by
    cases hs with
    | @take m q j msg hEv hqid hHb1 hCrash hMax =>
      have hjlt : j < y.size := lt_trans (hWF.hbForward _ _ hHb1) hnlt
      refine Silent.take 1 0 j msg ?_ hqid ?_ ?_ ?_
      · rw [ofList_append_event_ends hWF tail' hjlt]
        exact hEv
      · have h1 : Hb y j (nextIndex y (e :: evs)) := hHb1
        rw [nextIndex_append_ends hWF tail' (e :: evs)]
        exact (hb_append_iff_ends hWF hclsY hHoffY tail' hjlt hnlt).mp h1
      · rintro ⟨k, hkcr, -, hki⟩
        have hklt : k < y.size := by
          have h2 := (ofList_wellFormed_any (evs := evList y ++ tail')
            (dom := M.initDom p_ends) (dur := none)).hbForward _ _ hki
          rw [nextIndex_append_ends hWF tail' (e :: evs)] at h2
          omega
        exact hcrashfree k (by
          rw [← ofList_append_event_ends hWF tail' hklt]; exact hkcr)
      · intro j' msg' hj'Ev hj'qid hj'Hb _
        rw [nextIndex_append_ends hWF tail' (e :: evs)] at hj'Hb
        have hjlt' : j' < y.size := by
          have h2 := (ofList_wellFormed_any (evs := evList y ++ tail')
            (dom := M.initDom p_ends) (dur := none)).hbForward _ _ hj'Hb
          omega
        have hxEv : y.event j' = some (.recv 0 msg') := by
          rw [← ofList_append_event_ends hWF tail' hjlt']
          exact hj'Ev
        have hxHb : Hb y j' (nextIndex y (e :: evs)) :=
          (hb_append_iff_ends hWF hclsY hHoffY tail' hjlt' hnlt).mpr hj'Hb
        have hxCrash : ¬ y.CrashBetween j' (nextIndex y (e :: evs)) := by
          rintro ⟨k, hkcr, -, hki⟩
          have hklt : k < y.size := by
            have h2 := hWF.hbForward _ _ hki
            omega
          exact hcrashfree k hkcr
        rcases hMax j' msg' hxEv hj'qid hxHb hxCrash with rfl | hHb2
        · exact Or.inl rfl
        · exact Or.inr ((hb_append_iff_ends hWF hclsY hHoffY tail' hjlt' hjlt).mp hHb2)
    | @takeNone m q hMaxNone =>
      refine Silent.takeNone 1 0 ?_
      intro j' msg' hEvZ hqid hHbZ
      rw [nextIndex_append_ends hWF tail' (e :: evs)] at hHbZ
      have hjlt' : j' < y.size := by
        have h2 := (ofList_wellFormed_any (evs := evList y ++ tail')
          (dom := M.initDom p_ends) (dur := none)).hbForward _ _ hHbZ
        omega
      have hxEv : y.event j' = some (.recv 0 msg') := by
        rw [← ofList_append_event_ends hWF tail' hjlt']
        exact hEvZ
      have hxHb : Hb y j' (nextIndex y (e :: evs)) :=
        (hb_append_iff_ends hWF hclsY hHoffY tail' hjlt' hnlt).mpr hHbZ
      obtain ⟨k, hkcr, hjk, hki⟩ := hMaxNone j' msg' hxEv hqid hxHb
      have hklt : k < y.size := by
        have h2 := hWF.hbForward _ _ hki
        omega
      refine ⟨k, ?_, (hb_append_iff_ends hWF hclsY hHoffY tail' hjlt' hklt).mp hjk, ?_⟩
      · rw [ofList_append_event_ends hWF tail' hklt]
        exact hkcr
      · rw [nextIndex_append_ends hWF tail' (e :: evs)]
        exact (hb_append_iff_ends hWF hclsY hHoffY tail' hklt hnlt).mp hki
  rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
    hcellEq, htuEq, -⟩
  · exact ⟨t, tail', Or.inl rfl,
      Thread.silent 0 w hown hinstr hsilZ (hdomZ hL hforms' _) hth',
      hforms', hprog', haskImpl', hnoc'⟩
  · have hp1 : p1 = ⟨(.take 1 0), t.view (.take 1 0), t.touchOf t' (.take 1 0),
        h.timingCell 0, w, false⟩ := (Option.some.inj hs1).symm
    subst hp1
    have hp2 : p2 = ⟨(.take 1 0), t.view (.take 1 0), t.touchOf t' (.take 1 0),
        h.timingCell 0, p2.w, false⟩ := by
      cases p2 with
      | mk pi pv pt pcell pw ptk =>
        simp only [Pending.mk.injEq]
        exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
          htkEq.symm⟩
    rw [htuEq, hp2] at hth'
    exact ⟨t, tail', Or.inl rfl,
      Thread.silent 0 p2.w hown hinstr hsilZ (hdomZ hL hforms' _) hth',
      hforms', hprog', haskImpl', hnoc'⟩

end Gabbro.Core.Goal.M1.ProbB
