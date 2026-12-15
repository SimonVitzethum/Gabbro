module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.TakeNilEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Transfer of a thread of `p_ends` from an execution to the execution built by
  appending events to its event list (assignment K3-W8, continuation r4): by
  induction on the thread derivation, every constructor is rebuilt in the appended
  execution, whose events, program order, hand-overs, happens-before and
  timing-cell states agree with the original on the prefix, and the done case is
  `thread_done_append_ends`. The only freedoms are the state an unticked owed
  instruction names (recorded by `CtrlRel`) and, for a take that ends the thread,
  the newest answer the appended execution reads for it. The hypothesis on the
  ask tracks that a touch appendage is used only once the ask stands in the
  execution (or at the initial control, which the ask appendage covers).
-/

/-- The transfer of a thread of `p_ends` under appending. -/
theorem thread_transfer_append_ends {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) {y : Execution} (hyE : M.execsB p_ends h y)
    (hcrashfree : ∀ i, y.event i ≠ some .crash)
    (hnotended : ∀ i, y.event i ≠ some (.endCtx 0)) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M.code p_ends) h 0 t evs → endsInvX y t →
      (∀ p ∈ evs, y.event p.1 = some p.2) →
      ((∃ j, y.event j = some (.ask 0 0)) ∨ (t.pc = 2 ∧ t.owed = none)) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends) h
          0 tu (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, endsTailForm e) ∧
        ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
          (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
          (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
          ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
        ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
          ∃ j, y.event j = some (.ask 0 0)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  have hWF : y.WellFormed := hyE.1.1
  obtain ⟨_, _, _, _, _, _, -, -, -, hHoffY⟩ := hyE.1
  have hclsY : ∀ i e, y.event i = some e → endsBEventForm e :=
    (pEnds_b_class hE hrows hyE).1
  have hL : ∀ e ∈ evList y, endsBEventForm e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hWF he
    exact hclsY i e hi
  have hcpu : h.cpuFaults = false := (pEnds_rowsHold_faultfree hE hrows).2
  have hInstrCases : ∀ pc i, (M.code p_ends).instr pc = some i →
      (pc = 2 ∧ i = .ask 0) ∨ (pc = 3 ∧ i = .take 1 0) ∨
      (pc = 4 ∧ i = .msgPayload 2 1) ∨ (pc = 5 ∧ i = .branch 2 7) ∨
      (pc = 6 ∧ i = .stop) ∨ (pc = 7 ∧ i = .take 1 0) ∨
      (pc = 8 ∧ i = .send 0 0 0 0 false none) ∨ (pc = 9 ∧ i = .jump 7) :=
    fun pc i hi => pEnds_instr_cases hE hi
  have hdomZ : ∀ {L tail : List Ev}, (∀ e ∈ L, endsBEventForm e) →
      (∀ e ∈ tail, endsTailForm e) → ∀ i,
      (Execution.ofList (L ++ tail) (M.initDom p_ends) none).DomainAt 0 i 0 :=
    fun hL htail i => ends_append_domainAt_zero hL htail i
  have huarchEq := ends_append_uarchAt_eq (M := M) hWF
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun hi => ends_event_lt_size hWF hi
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _ hAsk
    obtain ⟨tu, tail, hrel, hforms, hprog, haskImpl, hnoc, hth⟩ :=
      thread_done_append_ends hE hrows hyE ht hAsk
    exact ⟨tu, tail, hrel, hth, hforms, hprog, haskImpl, hnoc⟩
  | @silent t t' ins evs dm w hown hinstr hs hdm hsub ih =>
    intro ht hev hAsk
    have hdm0 : dm = 0 := ends_domain_eq_zero hE hrows hyE hdm
    subst hdm0
    have hre : (∀ (z : Execution) (n : Nat),
          Silent z h.hash 0 n (t.atJoin (M.code p_ends).joinAt) ins t') →
        (∃ j, y.event j = some (.ask 0 0)) →
        ∃ (tu : TCtl) (tail : List Ev),
          CtrlRel t tu ∧
          Thread (Execution.ofList (evList y ++ tail) (M.initDom p_ends) none) (M.code p_ends)
            h 0 tu (evs ++ idxList (evList y).length tail) ∧
          (∀ e ∈ tail, endsTailForm e) ∧
          ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
            (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
            (∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∨
            ∃ k : Nat, ∃ m, tail[k]? = some (Ev.send 0 m 0 false none)) ∧
          ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
            ∃ j, y.event j = some (.ask 0 0)) ∧
          (∀ e ∈ tail, e ≠ .crash) := by
      intro hsilZ hAskY
      have hsucc : endsInvX y {t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          h.timingCell 0, w, false⟩} :=
        endsInvX_silent hInstrCases ht hown hinstr hs
      obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
        ih hsucc hev (Or.inl hAskY)
      rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl,
          Thread.silent 0 w hown hinstr (hsilZ _ _) (hdomZ hL hforms' _) hth',
          hforms', hprog', haskImpl', hnoc'⟩
      · have hp1 : p1 = ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl,
          Thread.silent 0 p2.w hown hinstr (hsilZ _ _) (hdomZ hL hforms' _) hth',
          hforms', hprog', haskImpl', hnoc'⟩
    have hAskOfPc : (∃ j, y.event j = some (.ask 0 0)) := by
      rcases hAsk with ha | ⟨hpc2, -⟩
      · exact ha
      · exfalso
        rw [hpc2] at hinstr
        rw [pEnds_instr_ask hE] at hinstr
        have hins : ins = .ask 0 := (Option.some.inj hinstr).symm
        rw [hins] at hs
        cases hs
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) :=
      hInstrCases t.pc ins hinstr
    · rw [rins] at hs
      cases hs
    · subst rins
      cases evs with
      | cons e evs =>
        have hnlt : nextIndex y (e :: evs) < y.size :=
          hlt_of_event (hev _ List.mem_cons_self)
        have hsucc : endsInvX y {t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
            t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} :=
          endsInvX_silent hInstrCases ht hown hinstr hs
        obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
          ih hsucc hev (Or.inl hAskOfPc)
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
      | nil =>
        obtain ⟨tail, hth, hforms, hprog, haskImpl, hnoc⟩ :=
          thread_append_take_end_ends hE hrows hyE hcrashfree hown hinstr hAskOfPc
        exact ⟨t, tail, Or.inl rfl, hth, hforms, hprog, haskImpl, hnoc⟩
    · subst rins
      cases hs
      exact hre (fun z n => Silent.msgPayload 2 1) hAskOfPc
    · subst rins
      cases hs with
      | branchTaken _ _ hr =>
        exact hre (fun z n => Silent.branchTaken 2 7 hr) hAskOfPc
      | branchNext _ _ hr =>
        exact hre (fun z n => Silent.branchNext 2 7 hr) hAskOfPc
    · rw [rins] at hs
      cases hs
    · subst rins
      cases evs with
      | cons e evs =>
        have hnlt : nextIndex y (e :: evs) < y.size :=
          hlt_of_event (hev _ List.mem_cons_self)
        have hsucc : endsInvX y {t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
            t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} :=
          endsInvX_silent hInstrCases ht hown hinstr hs
        obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
          ih hsucc hev (Or.inl hAskOfPc)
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
      | nil =>
        obtain ⟨tail, hth, hforms, hprog, haskImpl, hnoc⟩ :=
          thread_append_take_end_ends hE hrows hyE hcrashfree hown hinstr hAskOfPc
        exact ⟨t, tail, Or.inl rfl, hth, hforms, hprog, haskImpl, hnoc⟩
    · rw [rins] at hs
      cases hs
    · subst rins
      cases hs
      exact hre (fun z n => Silent.jump 7) hAskOfPc
  | @emit t t' ins i e evs dm w hown hinstr hem hdm hsub ih =>
    intro ht hev hAsk
    have hdm0 : dm = 0 := ends_domain_eq_zero hE hrows hyE hdm
    subst hdm0
    obtain ⟨heform, hsucc⟩ := endsInvX_emit hInstrCases ht hown hinstr hem
    have hAskY : ∃ j, y.event j = some (.ask 0 0) := by
      rcases heform with heAsk | ⟨m, heSend, -, -⟩
      · exact ⟨i, heAsk ▸ hev _ List.mem_cons_self⟩
      · rcases hAsk with ha | ⟨hpc2, -⟩
        · exact ha
        · exfalso
          obtain (⟨h1, rins⟩ | ⟨h1, rins⟩ | ⟨h1, rins⟩ | ⟨h1, rins⟩ | ⟨h1, rins⟩ | ⟨h1, rins⟩ |
            ⟨h1, rins⟩ | ⟨h1, rins⟩) := hInstrCases t.pc ins hinstr <;>
            first | omega | (subst rins; rw [heSend] at hem; cases hem)
    obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩ |
      ⟨-, rins⟩ | ⟨-, rins⟩) :=
      hInstrCases t.pc ins hinstr
    · subst rins
      cases hem with
      | ask q =>
        obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
          ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) (Or.inl hAskY)
        have hreg0 : (t.atJoin (M.code p_ends).joinAt).reg 0 = 0 :=
          ht.2.2.2.2.1 0 (by decide)
        have hemZ : ∀ w' : Nat, Emits
            (Execution.ofList (evList y ++ tail') (M.initDom p_ends) none) h
            (fun ins' => h.dur ins' w' (t.view ins')) 0 i (t.atJoin (M.code p_ends).joinAt)
            (.ask 0) (.ask 0 ((t.atJoin (M.code p_ends).joinAt).reg 0))
            (t.atJoin (M.code p_ends).joinAt).next := by
          intro w'
          exact Emits.ask (x := Execution.ofList (evList y ++ tail') (M.initDom p_ends)
            none) (hw := h) (dur := fun ins' => h.dur ins' w' (t.view ins')) (c := 0)
            (i := i) (t := t.atJoin (M.code p_ends).joinAt) 0
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
          htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 w hown hinstr (hemZ w) (hdomZ hL hforms' i) hth',
            hforms', hprog', haskImpl', hnoc'⟩
        · have hp1 : p1 = ⟨(.ask 0), t.view (.ask 0), t.touchOf (t.atJoin (M.code p_ends).joinAt).next (.ask 0),
              h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨(.ask 0), t.view (.ask 0), t.touchOf (t.atJoin (M.code p_ends).joinAt).next (.ask 0),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ hL hforms' i) hth',
            hforms', hprog', haskImpl', hnoc'⟩
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · subst rins
      cases hem with
      | @send q p label channel released auth ai hAuth =>
        have hai : ai = none := hAuth
        subst hai
        obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
          ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) (Or.inl hAskY)
        have hemZ : ∀ w' : Nat, Emits
            (Execution.ofList (evList y ++ tail') (M.initDom p_ends) none) h
            (fun ins' => h.dur ins' w' (t.view ins')) 0 i (t.atJoin (M.code p_ends).joinAt)
            (.send 0 0 0 0 false none)
            (.send 0 ⟨(t.atJoin (M.code p_ends).joinAt).reg 0,
              joinLabel (joinLabel (joinLabel 0 ((t.atJoin (M.code p_ends).joinAt).lab 0))
                (if false && (t.atJoin (M.code p_ends).joinAt).rel 0 then 0
                 else (t.atJoin (M.code p_ends).joinAt).lab 0))
              (t.atJoin (M.code p_ends).joinAt).ctlLab,
              (t.atJoin (M.code p_ends).joinAt).reg 0⟩ 0 false none)
            (t.atJoin (M.code p_ends).joinAt).next := by
          intro w'
          exact Emits.send 0 0 0 0 false none none rfl
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
          htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 w hown hinstr (hemZ w) (hdomZ hL hforms' i) hth',
            hforms', hprog', haskImpl', hnoc'⟩
        · have hp1 : p1 = ⟨(.send 0 0 0 0 false none), t.view (.send 0 0 0 0 false none),
              t.touchOf (t.atJoin (M.code p_ends).joinAt).next (.send 0 0 0 0 false none),
              h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨(.send 0 0 0 0 false none), t.view (.send 0 0 0 0 false none),
              t.touchOf (t.atJoin (M.code p_ends).joinAt).next (.send 0 0 0 0 false none),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ hL hforms' i) hth',
            hforms', hprog', haskImpl', hnoc'⟩
    · rw [rins] at hem
      cases hem
  | @tick t p i evs hown htk hu hsub ih =>
    intro ht hev hAsk
    have hsucc : endsInvX y {t with owed := some {p with ticked := true}} :=
      endsInvX_ticked ht hown
    have hAskSucc : (∃ j, y.event j = some (.ask 0 0)) ∨
        ({t with owed := some {p with ticked := true}}.pc = 2 ∧
          ({t with owed := some {p with ticked := true}}).owed = none) := by
      rcases hAsk with ha | ⟨-, ho2⟩
      · exact Or.inl ha
      · simp only [ho2, reduceCtorEq] at hown
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) hAskSucc
    have hi : i < y.size := hlt_of_event (hev _ List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M.initDom p_ends) none).uarchAt i
        p.cell = p.w := by
      rw [huarchEq tail' i hi.le p.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hprog', haskImpl',
        hnoc'⟩
    · have hp1 : p1 = {p with ticked := true} := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = {p with ticked := true} := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl, htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hprog', haskImpl',
        hnoc'⟩
  | @touch t p i evs hown htk hsub ih =>
    intro ht hev hAsk
    have hsucc : endsInvX y {t with owed := none} := endsInvX_unticked ht hown
    have hAskSucc : (∃ j, y.event j = some (.ask 0 0)) ∨
        ({t with owed := none}.pc = 2 ∧ ({t with owed := none}).owed = none) := by
      rcases hAsk with ha | ⟨hpc2, -⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hpc2, rfl⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) hAskSucc
    have htu : tu' = {t with owed := none} := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size := hlt_of_event (hev _ List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hforms', hprog', haskImpl', hnoc'⟩
    rw [← huarchEq tail' i hi.le p.cell]
    exact Thread.touch hown htk hth'
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hev hAsk
    have hdm0 : dm = 0 := ends_domain_eq_zero hE hrows hyE hdom
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) hAsk
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size := hlt_of_event (hev _ List.mem_cons_self)
    have htr := transientB_transfer_ends (x := y)
      (z := Execution.ofList (evList y ++ tail') (M.initDom p_ends) none)
      (code := M.code p_ends) hInstrCases (hw := h) (c := 0) (i := i) (bound := y.size)
      hi (fun j hj => ofList_append_event_ends hWF tail' hj)
      (fun ha hb => hb_append_iff_ends hWF hclsY hHoffY tail' ha hb)
      (fun j hj => hcrashfree j) hWF ofList_wellFormed_any htrans
    rw [← huarchEq tail' i hi.le (h.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ hL hforms' i) hpcEq hn htr hth',
      hforms', hprog', haskImpl', hnoc'⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ hev _
    exact (hnotended i (hev _ List.mem_cons_self)).elim
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ hev _
    exact (hnotended i (hev _ List.mem_cons_self)).elim
  | @answer t i m evs hsub ih =>
    intro ht hev hAsk
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) hAsk
    exact ⟨tu', tail', hrel', Thread.answer hth', hforms', hprog', haskImpl', hnoc'⟩
  | @crash t i evs hsub ih =>
    intro _ hev _
    exact (hcrashfree i (hev _ List.mem_cons_self)).elim
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _ _
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.ProbB
