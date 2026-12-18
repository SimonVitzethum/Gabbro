module

public import Core.Trusted.Proofs.K3.M1.Inout4.TransientB2
public import Core.Trusted.Proofs.K3.M1.Inout4.DoneMainB
public import Core.Trusted.Proofs.K3.BP.DetB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Transfer of a thread of the ask-once family from an execution to the execution
  built by appending events to its event list (assignment K3-W2b r4): by induction
  on the thread derivation, every constructor is rebuilt in the appended execution,
  whose events, program order, hand-overs, happens-before and timing-cell states
  agree with the original on the prefix. The only freedoms are the state an
  unticked owed instruction names at the end (recorded by `CtrlRel`) and, for a take
  that ends the thread, the newest answer the appended execution reads for it,
  handled by the Done continuation. The `p0` original is `Proofs/K3/PG/TransferB.lean`.
-/

/-- The transfer of a thread of the ask-once family under appending. -/
theorem inout_thread_transfer_append {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {hw : Hw} (hrows : M.rowsHold txt hw)
    (hcpu : hw.cpuFaults = false) {y : Execution} (hyE : M.execsB txt hw y)
    (sendMode : Bool) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M.code txt) hw 0 t evs →
      InoutBInv base t → (∀ p ∈ evs, y.event p.1 = some p.2) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
          (M.code txt) hw 0 tu (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, YEvFormInout e) ∧
        (sendMode = true → ∃ (k : Nat) (v : Nat),
          tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
        (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
          (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  obtain ⟨hWF, -, -, -, -, -, -, -, -, -, -, hHoffY⟩ := hyE.1
  have hcls : ∀ i e, y.event i = some e → BEventFormInout base e :=
    b_class_inout F hrows hyE
  have hLforms : ∀ e ∈ evList y, BEventFormInout base e := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_evList hWF he
    exact hcls i e hi
  have hdomZ : ∀ (tail' : List Ev), (∀ e ∈ tail', YEvFormInout e) → ∀ i,
      (Execution.ofList (evList y ++ tail') (M.initDom txt) none).DomainAt 0 i 0 :=
    fun tail' ht' i => domainAt_append_inout F hLforms ht' i
  have huarchEq : ∀ (tail' : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail') (M.initDom txt) none).uarchAt j cell =
        y.uarchAt j cell :=
    fun tail' j hj cell => uarchAt_eq_of_event_eq
      (fun k hk => ofList_append_event hWF tail' hk) j hj cell
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun {i} {e} hi => (hWF.domain i).mp (by rw [hi]; exact Option.isSome_some)
  have hrecvY : ∀ i m, y.event i = some (.recv 0 m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 :=
    fun i m hi => recv_label_inout F hyE i 0 m hi
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    obtain ⟨tu, tail, hrel, hforms, hsend, hhead, hnoc, hth⟩ :=
      inout_thread_done_append F hrows hyE sendMode ht
    exact ⟨tu, tail, hrel, hth, hforms, hsend, hhead, hnoc⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev
    have hdm0 : dm = 0 := domainAt_zero_inout F hrows hyE _ dm hdm
    subst hdm0
    have rebuild :
        (∀ (tail' : List Ev), (∀ e ∈ tail', YEvFormInout e) →
          Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none) hw.hash 0
            (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
              (evs ++ idxList (evList y).length tail'))
            (t.atJoin (M.code txt).joinAt) ins t') →
        InoutBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell 0, w, false⟩ } →
        ∃ (tu : TCtl) (tail : List Ev), CtrlRel t tu ∧
          Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
            (M.code txt) hw 0 tu (evs ++ idxList (evList y).length tail) ∧
          (∀ e ∈ tail, YEvFormInout e) ∧
          (sendMode = true → ∃ (k : Nat) (v : Nat),
            tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
          (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
            (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
          (∀ e ∈ tail, e ≠ .crash) := by
      intro hsZ hsucc
      obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ := ih hsucc hev
      rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
        hcellEq, htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl,
          Thread.silent 0 w hown hins (hsZ tail' hforms') (hdomZ tail' hforms' _)
            hth', hforms', hsend', hhead', hnoc'⟩
      · have hp1 : p1 = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, w,
            false⟩ := (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, p2.w,
            false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl,
          Thread.silent 0 p2.w hown hins (hsZ tail' hforms') (hdomZ tail' hforms' _)
            hth', hforms', hsend', hhead', hnoc'⟩
    obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hs
    · cases evs with
      | nil =>
        obtain ⟨tu, tail, hrel, hforms, hsend, hhead, hnoc, hth⟩ :=
          inout_thread_done_append F hrows hyE sendMode ht
        exact ⟨tu, tail, hrel, hth, hforms, hsend, hhead, hnoc⟩
      | cons e evs =>
        have hnextlt : e.1 < y.size := hlt_of_event (hev _ List.mem_cons_self)
        have hsZ : ∀ (tail' : List Ev), (∀ e ∈ tail', YEvFormInout e) →
            Silent (Execution.ofList (evList y ++ tail') (M.initDom txt) none) hw.hash
              0 (nextIndex (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
                ((e :: evs) ++ idxList (evList y).length tail'))
              (t.atJoin (M.code txt).joinAt) (.take 1 0) t' := by
          intro tail' hforms'
          cases hs with
          | @take _ _ j msg hEv hqid hHb1 hCrash1 hMax1 =>
            have hjlt : j < y.size := lt_trans (hWF.hbForward _ _ hHb1) hnextlt
            have hEvZ : (Execution.ofList (evList y ++ tail') (M.initDom txt)
                none).event j = some (.recv 0 msg) := by
              have h := ofList_append_event hWF tail' hjlt
              rw [hEv] at h
              exact h
            have hHbZ : Hb (Execution.ofList (evList y ++ tail') (M.initDom txt)
                none) j e.1 :=
              (hb_append_iff_inout hWF hcls hHoffY (M.initDom txt) tail' hjlt
                hnextlt).mpr hHb1
            have hCrashZ : ¬ (Execution.ofList (evList y ++ tail') (M.initDom txt)
                none).CrashBetween j e.1 :=
              fun hz => hCrash1
                ((crashBetween_append_iff_inout hWF hcls hHoffY (M.initDom txt) tail'
                  hjlt hnextlt).mp hz)
            have hzWF := ofList_wellFormed_any (evs := evList y ++ tail')
              (dom := M.initDom txt) (dur := none)
            refine Silent.take (t := t.atJoin (M.code txt).joinAt) 1 0 j msg hEvZ ?_
              hHbZ hCrashZ ?_
            · exact hqid
            · intro j' msg' hj'Ev hj'qid hj'Hb hj'Crash
              have hj'lt : j' < y.size := lt_trans (hzWF.hbForward _ _ hj'Hb) hnextlt
              have hEvX : y.event j' = some (.recv 0 msg') := by
                have h := ofList_append_event hWF tail' hj'lt
                rw [← h]
                exact hj'Ev
              have hHbX : Hb y j' e.1 :=
                (hb_append_iff_inout hWF hcls hHoffY (M.initDom txt) tail' hj'lt
                  hnextlt).mp hj'Hb
              have hCrashX : ¬ y.CrashBetween j' e.1 :=
                fun hy => hj'Crash
                  ((crashBetween_append_iff_inout hWF hcls hHoffY (M.initDom txt)
                    tail' hj'lt hnextlt).mpr hy)
              rcases hMax1 j' msg' hEvX hj'qid hHbX hCrashX with rfl | hHb2
              · exact Or.inl rfl
              · exact Or.inr
                  ((hb_append_iff_inout hWF hcls hHoffY (M.initDom txt) tail' hj'lt
                    hjlt).mpr hHb2)
          | @takeNone _ _ hnone1 =>
            have hzWF := ofList_wellFormed_any (evs := evList y ++ tail')
              (dom := M.initDom txt) (dur := none)
            refine Silent.takeNone (t := t.atJoin (M.code txt).joinAt) 1 0 ?_
            intro j' msg' hj'Ev hj'qid hj'Hb
            have hj'lt : j' < y.size := lt_trans (hzWF.hbForward _ _ hj'Hb) hnextlt
            have hEvX : y.event j' = some (.recv 0 msg') := by
              have h := ofList_append_event hWF tail' hj'lt
              rw [← h]
              exact hj'Ev
            have hHbX : Hb y j' e.1 :=
              (hb_append_iff_inout hWF hcls hHoffY (M.initDom txt) tail' hj'lt
                hnextlt).mp hj'Hb
            have hcrX := hnone1 j' msg' hEvX hj'qid hHbX
            exact (crashBetween_append_iff_inout hWF hcls hHoffY (M.initDom txt) tail'
              hj'lt hnextlt).mpr hcrX
        exact rebuild hsZ (bInv_silent_inout F hrecvY hown hins hs ht)
    · cases hs with
      | @msgPayload _ _ =>
        exact rebuild (fun tail' _ => Silent.msgPayload 2 1)
          (bInv_silent_inout (x := y) (evs := evs) F hrecvY hown hins
            (Silent.msgPayload 2 1) ht)
    · cases hs
    · cases hs with
      | @jump _ =>
        exact rebuild (fun tail' _ => Silent.jump (base + 1))
          (bInv_silent_inout (x := y) (evs := evs) F hrecvY hown hins
            (Silent.jump (base + 1)) ht)
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev
    have hdm0 : dm = 0 := domainAt_zero_inout F hrows hyE _ dm hdm
    subst hdm0
    have rebuild :
        (∀ (tail' : List Ev), (∀ e ∈ tail', YEvFormInout e) → ∀ w' : Nat,
          Emits (Execution.ofList (evList y ++ tail') (M.initDom txt) none) hw
            (fun ins'' => hw.dur ins'' w' (t.view ins'')) 0 i
            (t.atJoin (M.code txt).joinAt) ins e t') →
        InoutBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell 0, w, false⟩ } →
        ∃ (tu : TCtl) (tail : List Ev), CtrlRel t tu ∧
          Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none)
            (M.code txt) hw 0 tu ((i, e) :: evs ++ idxList (evList y).length tail) ∧
          (∀ e ∈ tail, YEvFormInout e) ∧
          (sendMode = true → ∃ (k : Nat) (v : Nat),
            tail[k]? = some (Ev.send 0 ⟨0, 0, v⟩ 0 false none) ∧ v < 2 ^ 64) ∧
          (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
            (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
          (∀ e ∈ tail, e ≠ .crash) := by
      intro hemZ hsucc
      obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
        ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
      rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
        hcellEq, htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl,
          Thread.emit 0 w hown hins (hemZ tail' hforms' w) (hdomZ tail' hforms' i)
            hth', hforms', hsend', hhead', hnoc'⟩
      · have hp1 : p1 = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, w,
            false⟩ := (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, p2.w,
            false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl,
          Thread.emit 0 p2.w hown hins (hemZ tail' hforms' p2.w)
            (hdomZ tail' hforms' i) hth', hforms', hsend', hhead', hnoc'⟩
    obtain (⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hem with
      | @ask _ =>
        exact rebuild (fun tail' _ w' => Emits.ask (x := Execution.ofList
            (evList y ++ tail') (M.initDom txt) none) (hw := hw)
          (dur := fun ins'' => hw.dur ins'' w' (t.view ins'')) (c := 0) (i := i)
          (t := t.atJoin (M.code txt).joinAt) 0)
          (bInv_emit_inout (x := y) (dm := 0) (w := w) F hown hins
            (Emits.ask (x := y) (hw := hw)
              (dur := fun ins'' => hw.dur ins'' w (t.view ins'')) (c := 0) (i := i)
              (t := t.atJoin (M.code txt).joinAt) 0) ht)
    · cases hem
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ ai hA =>
        have hai : ai = none := hA
        subst hai
        exact rebuild (fun tail' _ w' => Emits.send (x := Execution.ofList
            (evList y ++ tail') (M.initDom txt) none) (hw := hw)
          (dur := fun ins'' => hw.dur ins'' w' (t.view ins'')) (c := 0) (i := i)
          (t := t.atJoin (M.code txt).joinAt) 0 2 0 0 false none none rfl)
          (bInv_emit_inout (x := y) (dm := 0) (w := w) F hown hins
            (Emits.send (x := y) (hw := hw)
              (dur := fun ins'' => hw.dur ins'' w (t.view ins'')) (c := 0) (i := i)
              (t := t.atJoin (M.code txt).joinAt) 0 2 0 0 false none none rfl) ht)
    · cases hem
  | @tick t p i evs hown htk hu hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih (bInv_tick_inout ht hown) (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.tick 0 (hw.dur p.ins p.w p.view) p.ins.readsArrival)
        List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M.initDom txt) none).uarchAt i
        p.cell = p.w := by
      rw [huarchEq tail' i hi.le p.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hsend',
        hhead', hnoc'⟩
    · have hp1 : p1 = { p with ticked := true } := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = { p with ticked := true } := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl,
            htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hsend',
        hhead', hnoc'⟩
  | @touch t p i evs hown htk hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih (bInv_touch_inout ht hown) (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = { t with owed := none } := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.touch 0 p.cell
        (hw.touch (y.uarchAt i p.cell) p.ins p.touch)) List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hforms', hsend', hhead', hnoc'⟩
    rw [← huarchEq tail' i hi.le p.cell]
    exact Thread.touch hown htk hth'
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hev
    have hdm0 : dm = 0 := domainAt_zero_inout F hrows hyE _ dm hdom
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.spec 0 pc n (hw.timingCell 0) w sc ds)
        List.mem_cons_self)
    have htr := inout_transientB_transfer F hWF hcls hHoffY (dom := M.initDom txt)
      (tail := tail') hi htrans rfl (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl
      rfl rfl (fun r => rfl) (fun r => rfl)
    rw [← huarchEq tail' i hi.le (hw.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ tail' hforms' i) hpcEq hn htr hth', hforms', hsend',
      hhead', hnoc'⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    exact ⟨tu', tail', hrel', Thread.answer hth', hforms', hsend', hhead', hnoc'⟩
  | @crash t i evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih (bInv_init_inout F 0) (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = TCtl.init (M.code txt) 0 := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hforms', hsend', hhead', hnoc'⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.Inout
