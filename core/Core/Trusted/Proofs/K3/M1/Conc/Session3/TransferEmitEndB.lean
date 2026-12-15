module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.TransferB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The emit case of the end-state thread transfer over machine B (assignment
  K3-W5b r2, task 1): an emitting step of the session body is rebuilt in the
  appended execution, the continuation coming from the induction hypothesis
  at the specific successor control. This is the emit case of
  `sess_thread_transfer_append` with the induction hypothesis specialized to
  the successor (as `sess_thread_transfer_emit` has it general), for use by
  the end-state transfer `sess_thread_transfer_append_end`.
  -/

/-- The emit case of the end-state transfer of a thread of the session body
    under appending. -/
theorem sess_thread_transfer_emit_end {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {h : Hw} (hc : h.cpuFaults = false) {y : Execution} (hyE : M.execsB txt h y)
    {P : List Ev → Prop} {t t' : TCtl} {ins : Instr} {e : Ev} {i : Nat}
    {evs : List (Nat × Ev)} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hem : Emits y h (fun ins' => h.dur ins' w (t.view ins')) 0 i
      (t.atJoin (M.code txt).joinAt) ins e t')
    (hdm : y.DomainAt 0 i dm) (ht : SessBInv t)
    (hev : ∀ p ∈ (i, e) :: evs, y.event p.1 = some p.2)
    (ih : SessBInv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        h.timingCell dm, w, false⟩ } → (∀ p ∈ evs, y.event p.1 = some p.2) →
      ∃ tu tail, CtrlRel { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        h.timingCell dm, w, false⟩ } tu ∧
        Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail) :
    ∃ tu tail, CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail) (M.initDom txt) none) (M.code txt) h 0 tu
        (((i, e) :: evs) ++ idxList (evList y).length tail) ∧
      (∀ e ∈ tail, SessYEvForm e) ∧ tail ≠ [] ∧ P tail := by
  have hWF : y.WellFormed := hyE.1.1
  have hcls : ∀ i e, y.event i = some e → SessBEventForm e := sess_b_class F hc hyE
  have hLforms : ∀ e ∈ evList y, SessBEventForm e := sessBform_evList F hc hyE
  have hdomZ : ∀ (tail : List Ev), (∀ e ∈ tail, SessYEvForm e) → ∀ i,
      (Execution.ofList (evList y ++ tail) (M.initDom txt) none).DomainAt 0 i 0 :=
    fun tail ht i => sess_domainAt_append (F.domainsF 0) hLforms ht i
    have ht' : SessBInv t := ht
    obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, howed⟩ := ht
    have hdm0 : dm = 0 := sess_domainAt_zero F hc hyE _ dm hdm
    subst hdm0
    have hreg0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
    have hlab0' : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    have hlab2' : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := hlab 2
    have hctl' : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl, List.filter_nil]
    have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := t) hctl
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) :=
      F.instrCases t.pc ins hins
    · -- Ask.
      subst rins
      have hsucc := sessBInv_emit_ask ht' hpc1 hem (dm := 0) (w := w)
      cases hem with
      | ask q =>
        set t'ask : TCtl := (t.atJoin (M.code txt).joinAt).next with ht'askdef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
          hev pp (List.mem_cons_of_mem _ hp))
        refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
        simp only [hreg0]
        have hemZ : ∀ w', Emits (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h (fun ins' => h.dur ins' w' (t.view ins')) 0 i
            (t.atJoin (M.code txt).joinAt) (Instr.ask 0) (.ask 0 0)
            ((t.atJoin (M.code txt).joinAt).next) := by
          intro w'
          have h1 := Emits.ask (x := Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            (hw := h) (dur := fun ins' => h.dur ins' w' (t.view ins')) (c := 0) (i := i)
            (t := t.atJoin (M.code txt).joinAt) 0
          rwa [hreg0] at h1
        have hinstr : (M.code txt).instr t.pc = some (Instr.ask 0) := by
          rw [hpc1]
          exact F.instrAsk
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · exact Thread.emit 0 w hown hinstr (hemZ w) (hdomZ _ hY' _) hth'
        · have hp1 : p1 = ⟨Instr.ask 0, t.view (Instr.ask 0),
              t.touchOf t'ask (Instr.ask 0), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨Instr.ask 0, t.view (Instr.ask 0),
              t.touchOf t'ask (Instr.ask 0), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          exact Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ _ hY' _) hth'
    · rw [rins] at hem
      cases hem
    · rw [rins] at hem
      cases hem
    · -- Send.
      subst rins
      have hsucc := sessBInv_emit_send ht' hpc1 hem (dm := 0) (w := w)
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        subst hai
        set t'send : TCtl := (t.atJoin (M.code txt).joinAt).next with ht'senddef
        obtain ⟨tu', tail', hrel', hth', hY', htailne, hP'⟩ := ih hsucc (fun pp hp =>
          hev pp (List.mem_cons_of_mem _ hp))
        simp only [hreg0, hlab0', hlab2', hctlLab, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, ite_false, joinLabel, Nat.or_zero, Nat.zero_or]
        have hemZ : ∀ w', Emits (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
            h (fun ins' => h.dur ins' w' ((t.atJoin (M.code txt).joinAt).view ins')) 0 i
            (t.atJoin (M.code txt).joinAt) (.send 0 2 0 0 false none)
            (.send 0 ⟨0, 0, ((t.atJoin (M.code txt).joinAt).reg 2)⟩ 0 false none)
            ((t.atJoin (M.code txt).joinAt).next) :=
          fun w' => sess_emits_send ht' w' i
        have hinstr : (M.code txt).instr t.pc = some (.send 0 2 0 0 false none) := by
          rw [hpc1]
          exact F.instrSend
        rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq,
          hcellEq, htuEq, -⟩
        · refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
          exact Thread.emit 0 w hown hinstr (hemZ w) (hdomZ _ hY' _) hth'
        · have hp1 : p1 = ⟨.send 0 2 0 0 false none,
              t.view (.send 0 2 0 0 false none),
              t.touchOf t'send (.send 0 2 0 0 false none), h.timingCell 0, w, false⟩ :=
            (Option.some.inj hs1).symm
          subst hp1
          have hp2 : p2 = ⟨.send 0 2 0 0 false none,
              t.view (.send 0 2 0 0 false none),
              t.touchOf t'send (.send 0 2 0 0 false none), h.timingCell 0, p2.w, false⟩ := by
            cases p2 with
            | mk pi pv pt pcell pw ptk =>
              simp only [Pending.mk.injEq]
              refine ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro, ?_⟩
              exact htkEq.symm
          rw [htuEq, hp2] at hth'
          refine ⟨t, tail', Or.inl rfl, ?_, hY', htailne, hP'⟩
          exact Thread.emit 0 p2.w hown hinstr (hemZ p2.w) (hdomZ _ hY' _) hth'
    · rw [rins] at hem
      cases hem
  | @tick t pd i evs hown htk hu hsub ih =>

end Gabbro.Core.Goal.M1.Session
