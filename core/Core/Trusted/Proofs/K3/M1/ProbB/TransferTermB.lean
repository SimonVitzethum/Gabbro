module

public import Core.Trusted.Proofs.K3.M1.ProbB.TakeNilTermB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Transfer of a thread of `p_term` from an execution to the execution built by appending
  events to its event list (assignment K3-W8, continuation): by induction on the thread
  derivation, every constructor is rebuilt in the appended execution, whose events,
  program order, hand-overs, happens-before and timing-cell states agree with the original
  on the prefix, and the done case is `thread_done_append_term`. The only freedoms are the
  state an unticked owed instruction names (recorded by `CtrlRel`) and, for a take that
  ends the thread, the newest answer the appended execution reads for it. The hypothesis
  on the ask tracks that a touch appendage is used only once the ask stands in the
  execution (or at the initial control, which the ask appendage covers).
  Adapted from `Proofs/K3/PG/TransferB.lean`.
-/

/-- The transfer of a thread of `p_term` under appending. -/
theorem thread_transfer_append_term {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) {y : Execution} (hyE : M.execsB p_term h y)
    (hcrashfree : ∀ i, y.event i ≠ some .crash)
    (hnotended : ∀ i, y.event i ≠ some (.endCtx 0)) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M.code p_term) h 0 t evs → termInv t →
      (∀ p ∈ evs, y.event p.1 = some p.2) →
      ((∃ j, y.event j = some (.ask 0 0)) ∨ (t.pc = 3 ∧ t.owed = none)) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p_term) none) (M.code p_term) h
          0 tu (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, termTailForm e) ∧
        ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
          (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
          ∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∧
        ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
          ∃ j, y.event j = some (.ask 0 0)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  have hWF : y.WellFormed := hyE.1.1
  obtain ⟨_, _, _, _, _, _, -, -, -, hHoffY⟩ := hyE.1
  have hclsY : ∀ i e, y.event i = some e → termBEventForm e :=
    (pTerm_b_class hE hrows hyE).1
  have hL : ∀ e ∈ evList y, termBEventForm e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hWF he
    exact hclsY i e hi
  have hcpu : h.cpuFaults = false := (pTerm_rowsHold_faultfree hE hrows).2
  have hInstrCases : ∀ pc i, (M.code p_term).instr pc = some i →
      (pc = 3 ∧ i = .ask 0) ∨ (pc = 4 ∧ i = .const 3 0) ∨
      (pc = 5 ∧ i = .const 4 10) ∨ (pc = 6 ∧ i = .const 5 1) ∨
      (pc = 7 ∧ i = .take 1 0) ∨ (pc = 8 ∧ i = .msgPayload 2 1) ∨
      (pc = 9 ∧ i = .branch 2 13) ∨ (pc = 10 ∧ i = .arith .add 3 3 5) ∨
      (pc = 11 ∧ i = .arith .sub 6 4 3) ∨ (pc = 12 ∧ i = .branch 6 7) ∨
      (pc = 13 ∧ i = .stop) :=
    fun pc i hi => pTerm_instr_cases hE hi
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, termTailForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom p_term) none).DomainAt 0 i 0 :=
    fun tail hf i => domainAt_append_term (M := M) hL hf i
  have huarchEq : ∀ (tail : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail) (M.initDom p_term) none).uarchAt j cell =
        y.uarchAt j cell :=
    fun tail j hj cell => uarchAt_eq_of_event_eq
      (fun k hk => ofList_append_event_term hWF tail hk) j hj cell
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun hi => (hWF.domain _).mp (by rw [hi]; exact Option.isSome_some)
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _ hAsk
    obtain ⟨tu, tail, hrel, hforms, hprog, haskImpl, hnoc, hth⟩ :=
      thread_done_append_term hE hrows hyE ht hAsk
    exact ⟨tu, tail, hrel, hth, hforms, hprog, haskImpl, hnoc⟩
  | @silent t t' ins evs dm w hown hinstr hs hdm hsub ih =>
    intro ht hev hAsk
    have hdm0 : dm = 0 := by
      have h1 := domainAt_zero_of_term (y := y) hclsY hdm
      obtain ⟨_, hdomEq, -⟩ := hyE.1
      rw [h1, hdomEq]
      exact pTerm_initDom_zero 0
    subst hdm0
    have hre : ∀ {t'' : TCtl} {ins' : Instr},
        (M.code p_term).instr t.pc = some ins' →
        Silent y h.hash 0 (nextIndex y evs) (t.atJoin (M.code p_term).joinAt) ins' t'' →
        (∀ (z : Execution) (n : Nat),
          Silent z h.hash 0 n (t.atJoin (M.code p_term).joinAt) ins' t'') →
        (∃ j, y.event j = some (.ask 0 0)) →
        ∃ (tu : TCtl) (tail : List Ev),
          CtrlRel t tu ∧
          Thread (Execution.ofList (evList y ++ tail) (M.initDom p_term) none) (M.code p_term)
            h 0 tu (evs ++ idxList (evList y).length tail) ∧
          (∀ e ∈ tail, termTailForm e) ∧
          ((∃ k : Nat, tail[k]? = some (Ev.ask 0 0)) ∨
            (∃ k : Nat, tail[k]? = some (Ev.endCtx 0)) ∨
            ∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) ∧
          ((∃ k : Nat, ∃ cell w, tail[k]? = some (Ev.touch 0 cell w)) →
            ∃ j, y.event j = some (.ask 0 0)) ∧
          (∀ e ∈ tail, e ≠ .crash) := by
      intro t'' ins' hinstr' hs' hsilZ hAskY
      have hsucc : termInv {t'' with owed := some ⟨ins', t.view ins', t.touchOf t'' ins',
          h.timingCell 0, w, false⟩} :=
        (termInv_silent hInstrCases ht hown hinstr' hs').1
      obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
        ih hsucc hev (Or.inl hAskY)
      rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl,
          Thread.silent 0 w hown hinstr' (hsilZ _ _) (hdomZ tail' hforms' _) hth',
          hforms', hprog', haskImpl', hnoc'⟩
      · have hp1 : p1 = ⟨ins', t.view ins', t.touchOf t'' ins', h.timingCell 0, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨ins', t.view ins', t.touchOf t'' ins', h.timingCell 0, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl,
          Thread.silent 0 p2.w hown hinstr' (hsilZ _ _) (hdomZ tail' hforms' _) hth',
          hforms', hprog', haskImpl', hnoc'⟩
    obtain (hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase |
      hcase) := hInstrCases t.pc ins hinstr
    · rw [hcase.2] at hs
      cases hs
    · subst hcase.2
      cases hs
      have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
        rcases hAsk with ha | ⟨hpc3, -⟩
        · exact ha
        · exfalso
          rw [hpc3] at hinstr
          rw [pTerm_instr_ask hE] at hinstr
          cases hinstr
      exact hre hinstr hs (fun z n => Silent.const 3 0) hAskY'
    · subst hcase.2
      cases hs
      have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
        rcases hAsk with ha | ⟨hpc3, -⟩
        · exact ha
        · exfalso
          rw [hpc3] at hinstr
          rw [pTerm_instr_ask hE] at hinstr
          cases hinstr
      exact hre hinstr hs (fun z n => Silent.const 4 10) hAskY'
    · subst hcase.2
      cases hs
      have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
        rcases hAsk with ha | ⟨hpc3, -⟩
        · exact ha
        · exfalso
          rw [hpc3] at hinstr
          rw [pTerm_instr_ask hE] at hinstr
          cases hinstr
      exact hre hinstr hs (fun z n => Silent.const 5 1) hAskY'
    · subst hcase.2
      cases evs with
      | cons e evs =>
        have hnlt : nextIndex y (e :: evs) < y.size :=
          hlt_of_event (hev _ List.mem_cons_self)
        have hAskY' : ∃ j', y.event j' = some (.ask 0 0) := by
          rcases hAsk with ha | ⟨hpc3, -⟩
          · exact ha
          · exfalso
            rw [hpc3] at hinstr
            rw [pTerm_instr_ask hE] at hinstr
            cases hinstr
        have hsucc : termInv {t' with owed := some ⟨(.take 1 0), t.view (.take 1 0),
            t.touchOf t' (.take 1 0), h.timingCell 0, w, false⟩} :=
          (termInv_silent hInstrCases ht hown hinstr hs).1
        obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
          ih hsucc hev (Or.inl hAskY')
        have hsilZ : Silent (Execution.ofList (evList y ++ tail') (M.initDom p_term) none)
            h.hash 0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom p_term)
              none) ((e :: evs) ++ idxList (evList y).length tail'))
            (t.atJoin (M.code p_term).joinAt) (.take 1 0) t' := by
          cases hs with
          | @take m q j msg hEv hqid hHb1 hCrash hMax =>
            have hjlt : j < y.size := lt_trans (hWF.hbForward _ _ hHb1) hnlt
            refine Silent.take 1 0 j msg ?_ hqid ?_ ?_ ?_
            · rw [ofList_append_event_term hWF tail' hjlt]
              exact hEv
            · have h1 : Hb y j (nextIndex y (e :: evs)) := hHb1
              rw [nextIndex_append_term hWF tail' (e :: evs)]
              exact (hb_append_iff_term hWF hclsY hHoffY tail' hjlt hnlt).mp h1
            · rintro ⟨k, hkcr, -, hki⟩
              have hklt : k < y.size := by
                have h2 := (ofList_wellFormed_any (evs := evList y ++ tail')
                  (dom := M.initDom p_term) (dur := none)).hbForward _ _ hki
                rw [nextIndex_append_term hWF tail' (e :: evs)] at h2
                omega
              exact hcrashfree k (by
                rw [← ofList_append_event_term hWF tail' hklt]; exact hkcr)
            · intro j' msg' hj'Ev hj'qid hj'Hb _
              rw [nextIndex_append_term hWF tail' (e :: evs)] at hj'Hb
              have hjlt' : j' < y.size := by
                have h2 := (ofList_wellFormed_any (evs := evList y ++ tail')
                  (dom := M.initDom p_term) (dur := none)).hbForward _ _ hj'Hb
                omega
              have hxEv : y.event j' = some (.recv 0 msg') := by
                rw [← ofList_append_event_term hWF tail' hjlt']
                exact hj'Ev
              have hxHb : Hb y j' (nextIndex y (e :: evs)) :=
                (hb_append_iff_term hWF hclsY hHoffY tail' hjlt' hnlt).mpr hj'Hb
              have hxCrash : ¬ y.CrashBetween j' (nextIndex y (e :: evs)) := by
                rintro ⟨k, hkcr, -, hki⟩
                have hklt : k < y.size := by
                  have h2 := hWF.hbForward _ _ hki
                  omega
                exact hcrashfree k hkcr
              rcases hMax j' msg' hxEv hj'qid hxHb hxCrash with rfl | hHb2
              · exact Or.inl rfl
              · exact Or.inr ((hb_append_iff_term hWF hclsY hHoffY tail' hjlt' hjlt).mp hHb2)
          | @takeNone m q hMaxNone =>
            refine Silent.takeNone 1 0 ?_
            intro j' msg' hEvZ hqid hHbZ
            rw [nextIndex_append_term hWF tail' (e :: evs)] at hHbZ
            have hjlt' : j' < y.size := by
              have h2 := (ofList_wellFormed_any (evs := evList y ++ tail')
                (dom := M.initDom p_term) (dur := none)).hbForward _ _ hHbZ
              omega
            have hxEv : y.event j' = some (.recv 0 msg') := by
              rw [← ofList_append_event_term hWF tail' hjlt']
              exact hEvZ
            have hxHb : Hb y j' (nextIndex y (e :: evs)) :=
              (hb_append_iff_term hWF hclsY hHoffY tail' hjlt' hnlt).mpr hHbZ
            obtain ⟨k, hkcr, hjk, hki⟩ := hMaxNone j' msg' hxEv hqid hxHb
            have hklt : k < y.size := by
              have h2 := hWF.hbForward _ _ hki
              omega
            refine ⟨k, ?_, (hb_append_iff_term hWF hclsY hHoffY tail' hjlt' hklt).mp hjk, ?_⟩
            · rw [ofList_append_event_term hWF tail' hklt]
              exact hkcr
            · rw [nextIndex_append_term hWF tail' (e :: evs)]
              exact (hb_append_iff_term hWF hclsY hHoffY tail' hklt hnlt).mp hki
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown hinstr hsilZ (hdomZ tail' hforms' _) hth',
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
            Thread.silent 0 p2.w hown hinstr hsilZ (hdomZ tail' hforms' _) hth',
            hforms', hprog', haskImpl', hnoc'⟩
      | nil =>
        have hAskY' : ∃ j', y.event j' = some (.ask 0 0) := by
          rcases hAsk with ha | ⟨hpc3, -⟩
          · exact ha
          · exfalso
            rw [hpc3] at hinstr
            rw [pTerm_instr_ask hE] at hinstr
            cases hinstr
        obtain ⟨tail, hth, hforms, hprog, haskImpl, hnoc⟩ :=
          thread_append_take_end_term hE hrows hyE hcrashfree hown hinstr hAskY'
        exact ⟨t, tail, Or.inl rfl, hth, hforms, hprog, haskImpl, hnoc⟩
    · subst hcase.2
      cases hs
      have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
        rcases hAsk with ha | ⟨hpc3, -⟩
        · exact ha
        · exfalso
          rw [hpc3] at hinstr
          rw [pTerm_instr_ask hE] at hinstr
          cases hinstr
      exact hre hinstr hs (fun z n => Silent.msgPayload 2 1) hAskY'
    · subst hcase.2
      cases hs with
      | branchTaken _ _ hr =>
        have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
          rcases hAsk with ha | ⟨hpc3, -⟩
          · exact ha
          · exfalso
            rw [hpc3] at hinstr
            rw [pTerm_instr_ask hE] at hinstr
            cases hinstr
        exact hre hinstr hs (fun z n => Silent.branchTaken 2 13 hr) hAskY'
      | branchNext _ _ hr =>
        have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
          rcases hAsk with ha | ⟨hpc3, -⟩
          · exact ha
          · exfalso
            rw [hpc3] at hinstr
            rw [pTerm_instr_ask hE] at hinstr
            cases hinstr
        exact hre hinstr hs (fun z n => Silent.branchNext 2 13 hr) hAskY'
    · subst hcase.2
      cases hs
      have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
        rcases hAsk with ha | ⟨hpc3, -⟩
        · exact ha
        · exfalso
          rw [hpc3] at hinstr
          rw [pTerm_instr_ask hE] at hinstr
          cases hinstr
      exact hre hinstr hs (fun z n => Silent.arith .add 3 3 5) hAskY'
    · subst hcase.2
      cases hs
      have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
        rcases hAsk with ha | ⟨hpc3, -⟩
        · exact ha
        · exfalso
          rw [hpc3] at hinstr
          rw [pTerm_instr_ask hE] at hinstr
          cases hinstr
      exact hre hinstr hs (fun z n => Silent.arith .sub 6 4 3) hAskY'
    · subst hcase.2
      cases hs with
      | branchTaken _ _ hr =>
        have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
          rcases hAsk with ha | ⟨hpc3, -⟩
          · exact ha
          · exfalso
            rw [hpc3] at hinstr
            rw [pTerm_instr_ask hE] at hinstr
            cases hinstr
        exact hre hinstr hs (fun z n => Silent.branchTaken 6 7 hr) hAskY'
      | branchNext _ _ hr =>
        have hAskY' : ∃ j, y.event j = some (.ask 0 0) := by
          rcases hAsk with ha | ⟨hpc3, -⟩
          · exact ha
          · exfalso
            rw [hpc3] at hinstr
            rw [pTerm_instr_ask hE] at hinstr
            cases hinstr
        exact hre hinstr hs (fun z n => Silent.branchNext 6 7 hr) hAskY'
    · rw [hcase.2] at hs
      cases hs
  | @emit t t' ins i e evs dm w hown hinstr hem hdm hsub ih =>
    intro ht hev hAsk
    have hdm0 : dm = 0 := by
      have h1 := domainAt_zero_of_term (y := y) hclsY hdm
      obtain ⟨_, hdomEq, -⟩ := hyE.1
      rw [h1, hdomEq]
      exact pTerm_initDom_zero 0
    subst hdm0
    obtain ⟨heAsk, hsucc, -⟩ := termInv_emit hInstrCases ht hown hinstr hem
    have hAskY : ∃ j, y.event j = some (.ask 0 0) :=
      ⟨i, heAsk ▸ hev _ List.mem_cons_self⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih hsucc hev (Or.inl hAskY)
    obtain (hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase |
      hcase) := hInstrCases t.pc ins hinstr
    · subst hcase.2
      cases hem with
      | ask q =>
        have hreg0 : (t.atJoin (M.code p_term).joinAt).reg 0 = 0 :=
          ht.2.2.2.2.1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hemZ : ∀ w' : Nat, Emits
            (Execution.ofList (evList y ++ tail') (M.initDom p_term) none) h
            (fun ins' => h.dur ins' w' (t.view ins')) 0 i (t.atJoin (M.code p_term).joinAt)
            (.ask 0) (.ask 0 0) (t.atJoin (M.code p_term).joinAt).next := by
          intro w'
          have hem0 := Emits.ask (x := Execution.ofList (evList y ++ tail') (M.initDom p_term)
            none) (hw := h) (dur := fun ins' => h.dur ins' w' (t.view ins')) (c := 0)
            (i := i) (t := t.atJoin (M.code p_term).joinAt) 0
          rwa [hreg0] at hem0
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
          htuEq, -⟩
        · refine ⟨t, tail', Or.inl rfl, ?_, hforms', hprog', haskImpl', hnoc'⟩
          rw [heAsk]
          exact Thread.emit 0 w hown hinstr (hemZ w) (hdomZ tail' hforms' i) hth'
        · have hp1 : p1 = ⟨(.ask 0), t.view (.ask 0), t.touchOf t' (.ask 0),
              h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨(.ask 0), t.view (.ask 0), t.touchOf t' (.ask 0),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          refine ⟨t, tail', Or.inl rfl, ?_, hforms', hprog', haskImpl', hnoc'⟩
          rw [heAsk]
          exact Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ tail' hforms' i) hth'
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
    · rw [hcase.2] at hem
      cases hem
  | @tick t p i evs hown htk hu hsub ih =>
    intro ht hev hAsk
    have hsucc : termInv {t with owed := some {p with ticked := true}} :=
      termInv_ticked ht hown
    have hAskSucc : (∃ j, y.event j = some (.ask 0 0)) ∨
        ({t with owed := some {p with ticked := true}}.pc = 3 ∧
          ({t with owed := some {p with ticked := true}}).owed = none) := by
      rcases hAsk with ha | ⟨-, ho3⟩
      · exact Or.inl ha
      · simp only [ho3, reduceCtorEq] at hown
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) hAskSucc
    have hi : i < y.size := hlt_of_event (hev _ List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M.initDom p_term) none).uarchAt i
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
    have hsucc : termInv {t with owed := none} := termInv_unticked ht hown
    have hAskSucc : (∃ j, y.event j = some (.ask 0 0)) ∨
        ({t with owed := none}.pc = 3 ∧ ({t with owed := none}).owed = none) := by
      rcases hAsk with ha | ⟨hpc3, -⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hpc3, rfl⟩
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
    have hdm0 : dm = 0 := by
      have h1 := domainAt_zero_of_term (y := y) hclsY hdom
      obtain ⟨_, hdomEq, -⟩ := hyE.1
      rw [h1, hdomEq]
      exact pTerm_initDom_zero 0
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hforms', hprog', haskImpl', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp)) hAsk
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size := hlt_of_event (hev _ List.mem_cons_self)
    have htr := transientB_transfer_term (x := y)
      (z := Execution.ofList (evList y ++ tail') (M.initDom p_term) none)
      (code := M.code p_term) hInstrCases (hw := h) (c := 0) (i := i) (bound := y.size)
      hi (fun j hj => ofList_append_event_term hWF tail' hj)
      (fun ha hb => hb_append_iff_term hWF hclsY hHoffY tail' ha hb)
      (fun j hj => hcrashfree j) hWF ofList_wellFormed_any htrans
    rw [← huarchEq tail' i hi.le (h.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ tail' hforms' i) hpcEq hn htr hth',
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
