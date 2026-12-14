module

public import Core.Trusted.Proofs.K3.PG.DoneAppendB
public import Core.Trusted.Proofs.K3.BP.TransientB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Transfer of a thread of `p0` from an execution to the execution built by appending events
  to its event list (assignment K3-PG): by induction on the thread derivation, every
  constructor is rebuilt in the appended execution, whose events, program order, hand-overs,
  happens-before and timing-cell states agree with the original on the prefix. The only
  freedom is the state named by a still-unticked owed instruction at the end, which the
  appending construction of `DoneAppendB` fixes; a tick already present fixes it, and the
  relation `CtrlRel` records exactly that.
-/

/-- The transfer of a thread of `p0` under appending. -/
theorem thread_transfer_append {h : Hw} (hrows : M0.rowsHold p0 h) (hcpu : h.cpuFaults = false)
    {y : Execution} (hyE : M0.execsB p0 h y) (sendMode : Bool) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M0.code p0) h 0 t evs → BInvD h t →
      (∀ p ∈ evs, y.event p.1 = some p.2) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M0.initDom p0) none) (M0.code p0) h 0 tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, YEvForm e) ∧
        (sendMode = true → ∃ k : Nat, tail[k]? = some sendEvN) ∧
        (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
          (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  have hWF : y.WellFormed := hyE.1.1
  have hcls : ∀ i e, y.event i = some e → BEventForm e := b_class hrows hyE
  have hdomY : ∀ i d, y.DomainAt 0 i d → d = 0 := domainAt_zero_of_execsB hrows hyE
  have hLforms : ∀ e ∈ evList y, BEventForm e := bform_evList hrows hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, YEvForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).DomainAt 0 i 0 :=
    fun tail ht i => domainAt_append_bform hLforms (fun e he => yEvForm_bform (ht e he)) i
  have huarchEq : ∀ (tail : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail) (M0.initDom p0) none).uarchAt j cell =
        y.uarchAt j cell :=
    fun tail j hj cell => uarchAt_eq_of_event_eq
      (fun k hk => ofList_append_event hWF tail hk) j hj cell
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun {i} {e} hi => (hWF.domain i).mp (by rw [hi]; exact Option.isSome_some)
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _
    obtain ⟨tu, tail, hrel, hforms, hsend, hhead, hnoc, hth⟩ :=
      thread_done_append hrows hcpu hyE sendMode ht
    exact ⟨tu, tail, hrel, hth, hforms, hsend, hhead, hnoc⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
    · rw [rins] at hs
      cases hs
    · subst rins
      cases hs with
      | jump k =>
        have hdm0 : dm = 0 := hdomY _ dm hdm
        subst hdm0
        have hsucc : BInvD h {{t.atJoin (M0.code p0).joinAt with pc := 0} with
            owed := some ⟨Instr.jump 0, t.view (Instr.jump 0),
            t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 0} (Instr.jump 0),
            h.timingCell 0, w, false⟩} :=
          bInvD_silent_jump (bInvD_atJoin ht (M0.code p0).joinAt) hpc1 rfl
        obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ := ih hsucc hev
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown (instr_jump_of_pc_one hpc1) (Silent.jump 0)
              (hdomZ tail' hforms' _) hth', hforms', hsend', hhead', hnoc'⟩
        · have hp1 : p1 = ⟨Instr.jump 0, t.view (Instr.jump 0),
              t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 0} (Instr.jump 0), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.jump 0, t.view (Instr.jump 0),
              t.touchOf {t.atJoin (M0.code p0).joinAt with pc := 0} (Instr.jump 0),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 p2.w hown (instr_jump_of_pc_one hpc1) (Silent.jump 0)
              (hdomZ tail' hforms' _) hth', hforms', hsend', hhead', hnoc'⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
    · subst rins
      cases hem with
      | send q0 p0 lb ch rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        have hdm0 : dm = 0 := hdomY i dm hdm
        subst hdm0
        have hsucc : BInvD h {(t.atJoin (M0.code p0).joinAt).next with
            owed := some ⟨Instr.send 0 0 0 0 false none,
            t.view (Instr.send 0 0 0 0 false none),
            t.touchOf (t.atJoin (M0.code p0).joinAt).next (Instr.send 0 0 0 0 false none),
            h.timingCell 0, w, false⟩} :=
          bInvD_emit_send (bInvD_atJoin ht (M0.code p0).joinAt) hpc1 rfl
        obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
          ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        have hreg0 : (t.atJoin (M0.code p0).joinAt).reg 0 = 0 := ht.1.1 0
        have hlab0 : (t.atJoin (M0.code p0).joinAt).lab 0 = 0 := ht.1.2.1 0
        have hrel0 : (t.atJoin (M0.code p0).joinAt).rel 0 = false := ht.1.2.2.1 0
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] :=
          (bInv_atJoin ht.1 (M0.code p0).joinAt).2.2.2.2.2.2.2.1
        have hctlLab : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        simp only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, ↓reduceIte, joinLabel,
          Nat.or_zero, Nat.zero_or, sendEvN]
        have hemZ : ∀ w' : Nat, Emits (Execution.ofList (evList y ++ tail') (M0.initDom p0) none)
            h (fun ins' => h.dur ins' w' (t.view ins')) 0 i (t.atJoin (M0.code p0).joinAt)
            (Instr.send 0 0 0 0 false none) sendEvN ((t.atJoin (M0.code p0).joinAt).next) :=
          fun w' => emits_send_binv ht.1 w' i
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 w hown (instr_send_of_pc_zero hpc1) (hemZ w)
              (hdomZ tail' hforms' i) hth', hforms', hsend', hhead', hnoc'⟩
        · have hp1 : p1 = ⟨Instr.send 0 0 0 0 false none,
              t.view (Instr.send 0 0 0 0 false none),
              t.touchOf (t.atJoin (M0.code p0).joinAt).next (Instr.send 0 0 0 0 false none), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.send 0 0 0 0 false none,
              t.view (Instr.send 0 0 0 0 false none),
              t.touchOf (t.atJoin (M0.code p0).joinAt).next (Instr.send 0 0 0 0 false none),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 p2.w hown (instr_send_of_pc_zero hpc1) (hemZ p2.w)
              (hdomZ tail' hforms' i) hth', hforms', hsend', hhead', hnoc'⟩
    · rw [rins] at hem
      cases hem
  | @tick t p i evs hown htk hu hsub ih =>
    intro ht hev
    have hsucc : BInvD h {t with owed := some {p with ticked := true}} :=
      bInvD_tick ht hown htk
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.tick 0 (h.dur p.ins p.w p.view) p.ins.readsArrival)
        List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M0.initDom p0) none).uarchAt i p.cell =
        p.w := by
      rw [huarchEq tail' i hi.le p.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hsend', hhead', hnoc'⟩
    · have hp1 : p1 = {p with ticked := true} := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = {p with ticked := true} := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl, htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hsend', hhead', hnoc'⟩
  | @touch t p i evs hown htk hsub ih =>
    intro ht hev
    have hsucc : BInvD h {t with owed := none} := bInvD_touch ht hown htk
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = {t with owed := none} := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.touch 0 p.cell (h.touch (y.uarchAt i p.cell) p.ins p.touch))
        List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hforms', hsend', hhead', hnoc'⟩
    rw [← huarchEq tail' i hi.le p.cell]
    exact Thread.touch hown htk hth'
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htrans hsub ih =>
    intro ht hev
    have hdm0 : dm = 0 := hdomY i dm hdom
    subst hdm0
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.spec 0 pc n (h.timingCell 0) w sc ds) List.mem_cons_self)
    have htr := transientB_transfer_pg (x := y)
      (z := Execution.ofList (evList y ++ tail') (M0.initDom p0) none)
      (done := ([] : List (Ctx × Nat))) (fw := ([] : List (Nat × Nat)))
      (t2 := {t with pc := pc}) htrans rfl
      (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl rfl
    rw [← huarchEq tail' i hi.le (h.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ tail' hforms' i) hpcEq hn htr hth',
      hforms', hsend', hhead', hnoc'⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    exact ⟨tu', tail', hrel', Thread.answer hth', hforms', hsend', hhead', hnoc'⟩
  | @crash t i evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih (bInvD_init h 0) (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = TCtl.init (M0.code p0) 0 := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hforms', hsend', hhead', hnoc'⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal
