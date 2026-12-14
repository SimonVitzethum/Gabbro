module

public import Core.Trusted.Proofs.K3.M1.FamB5.DoneMainF1B
public import Core.Trusted.Proofs.K3.M1.FamB5.TransientF1B
public import Core.Trusted.Proofs.K3.BP.DetB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Transfer of a thread of a family program from an execution to the execution built by
  appending events to its event list (assignment K3-W1e): by induction on the thread
  derivation, every constructor is rebuilt in the appended execution, whose events,
  program order, hand-overs, happens-before and timing-cell states agree with the
  original on the prefix. The only freedom is the state named by a still-unticked owed
  instruction at the end, which the appending construction of `DoneMainF1B` fixes; a
  tick already present fixes it, and the relation `CtrlRel` records exactly that. The
  `p0` original is `Proofs/K3/PG/TransferB.lean`.
  -/

/-- Context `0` is in domain `0` at every index of every execution of a family program:
    no switch and no spawn occurs, and its starting domain is `0`. -/
theorem f1_domainAt_zero {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdom0 : (M.initDom p) 0 = 0)
    {h : Hw} (hcpu : h.cpuFaults = false) {z : Execution} (hz : M.execsB p h z) :
    ∀ i d, z.DomainAt 0 i d → d = 0 := by
  have hdom0' : z.domain0 = M.initDom p := hz.1.2.1
  have hform : ∀ i e, z.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hz
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
  · rcases hform s _ hs with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · rcases hform s _ hs with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
    · rw [hdom0'] at hdom
      rw [← hdom]
      exact hdom0

/-- Every event of the event list of an execution of a family program has the classified
    form. -/
theorem f1Bform_evList {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {y : Execution} (hyE : M.execsB p h y) :
    ∀ e ∈ evList y, f1BEventForm head lbl ch qlab e := by
  intro e he
  obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 he
  exact f1_b_class hInstr hentry hout hlabel hcpu hyE i e hi

/-- The transfer of a thread of a family program under appending. -/
theorem f1_thread_transfer_append {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) (hdom0 : (M.initDom p) 0 = 0)
    {h : Hw} (hcpu : h.cpuFaults = false) {y : Execution} (hyE : M.execsB p h y)
    (sendMode : Bool) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y (M.code p) h 0 t evs →
      f1BInv head lbl ch t →
      (∀ p ∈ evs, y.event p.1 = some p.2) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom p) none) (M.code p) h 0 tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, f1YEvForm lbl ch qlab e) ∧
        (sendMode = true → ∃ k : Nat, tail[k]? = some (f1SendEv lbl ch)) ∧
        (sendMode = false → ∃ e, tail = [e] ∧ e.ctx = 0 ∧
          (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  have hWF : y.WellFormed := hyE.1.1
  have hdomY : ∀ i d, y.DomainAt 0 i d → d = 0 :=
    f1_domainAt_zero hInstr hentry hout hlabel hdom0 hcpu hyE
  have hLforms : ∀ e ∈ evList y, f1BEventForm head lbl ch qlab e :=
    f1Bform_evList hInstr hentry hout hlabel hcpu hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, f1YEvForm lbl ch qlab e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).DomainAt 0 i 0 :=
    fun tail ht i => f1_domainAt_append hdom0 hLforms ht i
  have huarchEq : ∀ (tail : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail) (M.initDom p) none).uarchAt j cell =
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
      f1_thread_done_append hInstrF hdom0 hLforms sendMode ht
    exact ⟨tu, tail, hrel, hth, hforms, hsend, hhead, hnoc⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
    · rw [rins] at hs
      cases hs
    · subst rins
      cases hs with
      | jump k =>
        have hdm0 : dm = 0 := hdomY _ dm hdm
        subst hdm0
        have hsucc : f1BInv head lbl ch {{t.atJoin (M.code p).joinAt with pc := head} with
            owed := some ⟨.jump head, t.view (.jump head),
            t.touchOf {t.atJoin (M.code p).joinAt with pc := head} (.jump head),
            h.timingCell 0, w, false⟩} :=
          f1BInv_silent_jump (f1BInv_atJoin ht (M.code p).joinAt) hpc1
        obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ := ih hsucc hev
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 w hown (f1_instr_jump_of_pc hInstrF hpc1) (Silent.jump head)
              (hdomZ tail' hforms' _) hth', hforms', hsend', hhead', hnoc'⟩
        · have hp1 : p1 = ⟨.jump head, t.view (.jump head),
              t.touchOf {t.atJoin (M.code p).joinAt with pc := head} (.jump head),
              h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨.jump head, t.view (.jump head),
              t.touchOf {t.atJoin (M.code p).joinAt with pc := head} (.jump head),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.silent 0 p2.w hown (f1_instr_jump_of_pc hInstrF hpc1) (Silent.jump head)
              (hdomZ tail' hforms' _) hth', hforms', hsend', hhead', hnoc'⟩
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
    · subst rins
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        have hdm0 : dm = 0 := hdomY i dm hdm
        subst hdm0
        have hsucc : f1BInv head lbl ch {(t.atJoin (M.code p).joinAt).next with
            owed := some ⟨.send 0 0 lbl ch false none,
            t.view (.send 0 0 lbl ch false none),
            t.touchOf (t.atJoin (M.code p).joinAt).next (.send 0 0 lbl ch false none),
            h.timingCell 0, w, false⟩} :=
          f1BInv_emit_send (f1BInv_atJoin ht (M.code p).joinAt) hpc1
        obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
          ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        have hreg0 : (t.atJoin (M.code p).joinAt).reg 0 = 0 := ht.1 0
        have hlab0 : (t.atJoin (M.code p).joinAt).lab 0 = 0 := ht.2.1 0
        have hrel0 : (t.atJoin (M.code p).joinAt).rel 0 = false := ht.2.2.1 0
        have hctl' : (t.atJoin (M.code p).joinAt).ctl = [] :=
          (f1BInv_atJoin ht (M.code p).joinAt).2.2.2.2.2.2.2.1
        have hctlLab : (t.atJoin (M.code p).joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        simp only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, ↓reduceIte, joinLabel,
          Nat.or_zero, Nat.zero_or, f1SendEv]
        have hemZ : ∀ w' : Nat, Emits (Execution.ofList (evList y ++ tail') (M.initDom p) none)
            h (fun ins' => h.dur ins' w' (t.view ins')) 0 i (t.atJoin (M.code p).joinAt)
            (.send 0 0 lbl ch false none) (f1SendEv lbl ch) ((t.atJoin (M.code p).joinAt).next) :=
          fun w' => f1_emits_send ht w' i
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq, htuEq, -⟩
        · exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 w hown (f1_instr_send_of_pc hInstrF hpc1) (hemZ w)
              (hdomZ tail' hforms' i) hth', hforms', hsend', hhead', hnoc'⟩
        · have hp1 : p1 = ⟨.send 0 0 lbl ch false none,
              t.view (.send 0 0 lbl ch false none),
              t.touchOf (t.atJoin (M.code p).joinAt).next (.send 0 0 lbl ch false none), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨.send 0 0 lbl ch false none,
              t.view (.send 0 0 lbl ch false none),
              t.touchOf (t.atJoin (M.code p).joinAt).next (.send 0 0 lbl ch false none),
              h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
                htkEq.symm⟩
          rw [htuEq, hp2] at hth'
          exact ⟨t, tail', Or.inl rfl,
            Thread.emit 0 p2.w hown (f1_instr_send_of_pc hInstrF hpc1) (hemZ p2.w)
              (hdomZ tail' hforms' i) hth', hforms', hsend', hhead', hnoc'⟩
    · rw [rins] at hem
      cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hev
    have hsucc : f1BInv head lbl ch {t with owed := some {pd with ticked := true}} :=
      f1BInv_tick ht hown htk
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.tick 0 (h.dur pd.ins pd.w pd.view) pd.ins.readsArrival)
        List.mem_cons_self)
    have huZ : (Execution.ofList (evList y ++ tail') (M.initDom p) none).uarchAt i pd.cell =
        pd.w := by
      rw [huarchEq tail' i hi.le pd.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hsend', hhead', hnoc'⟩
    · have hp1 : p1 = {pd with ticked := true} := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = {pd with ticked := true} := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl, htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hsend', hhead', hnoc'⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hev
    have hsucc : f1BInv head lbl ch {t with owed := none} := f1BInv_touch ht hown htk
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = {t with owed := none} := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size :=
      hlt_of_event (hev (i, Ev.touch 0 pd.cell (h.touch (y.uarchAt i pd.cell) pd.ins pd.touch))
        List.mem_cons_self)
    refine ⟨t, tail', Or.inl rfl, ?_, hforms', hsend', hhead', hnoc'⟩
    rw [← huarchEq tail' i hi.le pd.cell]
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
    have htr := f1_transientB_transfer hInstr (x := y)
      (z := Execution.ofList (evList y ++ tail') (M.initDom p) none)
      (done := ([] : List (Ctx × Nat))) (fw := ([] : List (Nat × Nat)))
      (t2 := {t with pc := pc}) htrans rfl
      (fun r => rfl) (fun r => rfl) (fun r => rfl) rfl rfl
    rw [← huarchEq tail' i hi.le (h.timingCell 0)] at htr
    exact ⟨t, tail', Or.inl rfl,
      Thread.spec 0 hown (hdomZ tail' hforms' i) hpcEq hn htr hth',
      hforms', hsend', hhead', hnoc'⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    exact ⟨tu', tail', hrel', Thread.answer hth', hforms', hsend', hhead', hnoc'⟩
  | @crash t i evs hsub ih =>
    intro ht hev
    obtain ⟨tu', tail', hrel', hth', hforms', hsend', hhead', hnoc'⟩ :=
      ih (f1BInv_init hentry 0) (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
    have htu : tu' = TCtl.init (M.code p) 0 := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hforms', hsend', hhead', hnoc'⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _
    rw [hcpu] at hg
    cases hg

end Gabbro.Core.Goal.M1.FamB5
