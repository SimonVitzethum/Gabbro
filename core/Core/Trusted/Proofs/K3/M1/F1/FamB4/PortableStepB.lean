module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableTouchB
public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableStepsB
public import Core.Trusted.Proofs.K3.B.NoiseB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  The replay simulation for portability over machine B at a family program: a thread of
  context `0` under hardware `h` is replayed under hardware `h'` by induction on its
  `Thread` derivation, keeping the send, the tick (with the new duration), the touch (with
  the new touch), answers and crashes, and dropping transient runs; the pending tick of the
  replay owes the timing-cell state the built list has reached. This is `B/PortableBStep.lean`
  with code, domain map, head address, send label, channel and answer labels as parameters.
-/

/-- The portability simulation over machine B at a family program. -/
theorem f1_simThread {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstrF : ∀ pc, (M.code p).instr pc =
      if pc = head then some (.send 0 0 lbl ch false none)
      else if pc = head + 1 then some (.jump head) else none)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head) (hdom0 : (M.initDom p) 0 = 0)
    {x : Execution} {h h' : Hw} (hc : h.cpuFaults = false)
    (hrecv : ∀ m : Message, (∃ i, x.event i = some (.recv 0 m)) →
      m.label = qlab m.qid ∧ m.payload < 2 ^ 64) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p) h 0 t evs →
      f1BInv head lbl ch t →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      ∀ (tu : TCtl) (lst : List Ev), f1BInv head lbl ch tu → tu.pc = t.pc →
        (∀ e ∈ lst, f1YEvForm lbl ch qlab e) → PendCorr (h'.timingCell 0) t tu lst →
        ∃ (tail : List Ev) (tu' tEnd : TCtl),
          Thread (Execution.ofList (lst ++ tail) (M.initDom p) none) (M.code p) h' 0 tu
            (idxList lst.length tail) ∧
          (∀ e ∈ tail, f1YEvForm lbl ch qlab e) ∧ f1BInv head lbl ch tu' ∧
          f1BInv head lbl ch tEnd ∧ tu'.pc = tEnd.pc ∧
          PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
          threadSurvEvs (lst ++ tail) 0 =
            threadSurvEvs lst 0 ++ evs.filterMap (fun p => threadSurvEv 0 p.2) ∧
          ∀ e ∈ tail, e = .crash → ∃ p ∈ evs, p.2 = .crash := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _ tu lst hu hpc _ hpend
    refine ⟨[], tu, t, Thread.done tu, fun e he => absurd he List.not_mem_nil, hu, ht, hpc, ?_,
      ?_, fun e he => absurd he List.not_mem_nil⟩
    · rw [List.append_nil]
      exact hpend
    · simp only [threadSurvEvs, List.filterMap_append, List.filterMap_nil, List.append_nil]
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev tu lst hu hpc hlst hpend
    have hat := f1BInv_atJoin ht (M.code p).joinAt
    obtain ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA, -⟩ := hat
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ |
      ⟨pp, h0, -, -, -⟩
    · obtain (⟨hpcx, rins⟩ | ⟨hpcx, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        have hctl' : (t.atJoin (M.code p).joinAt).ctl = [] := hctlA
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = head + 1 := by rw [hpc, hpcx]
        have hinstrTu : (M.code p).instr tu.pc = some (.jump head) := by
          rw [hpcTu, hInstrF]
          simp only [show ¬ (head + 1 = head) by omega, ↓reduceIte]
        cases hs with
        | jump k =>
          have hctlTu : (tu.atJoin (M.code p).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hu.2.2.2.2.2.2.2.1, List.filter_nil]
          have hsuccInv : f1BInv head lbl ch { { tu.atJoin (M.code p).joinAt with pc := head } with
              owed := some ⟨.jump head, tu.view (.jump head),
                tu.touchOf { tu.atJoin (M.code p).joinAt with pc := head } (.jump head),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
            ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1,
              hu.2.2.2.2.2.2.1, hctlTu,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩
          have hpend' : PendCorr (h'.timingCell 0)
              { { t.atJoin (M.code p).joinAt with pc := head } with
                owed := some ⟨.jump head, t.view (.jump head),
                  t.touchOf { t.atJoin (M.code p).joinAt with pc := head } (.jump head),
                  h.timingCell dm, w, false⟩ }
              { { tu.atJoin (M.code p).joinAt with pc := head } with
                owed := some ⟨.jump head, tu.view (.jump head),
                  tu.touchOf { tu.atJoin (M.code p).joinAt with pc := head } (.jump head),
                  h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } lst :=
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
            hcrash'⟩ :=
            ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩ hev _ lst hsuccInv rfl
              hlst hpend'
          refine ⟨tail', tu'', tEnd, ?_, hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
            hcrash'⟩
          have hforms : ∀ e ∈ lst ++ tail', f1YEvForm lbl ch qlab e :=
            fun e he => (List.mem_append.mp he).elim (hlst e) (hforms' e)
          have hdom : (Execution.ofList (lst ++ tail') (M.initDom p) none).DomainAt 0
              (nextIndex (Execution.ofList (lst ++ tail') (M.initDom p) none)
                (idxList lst.length tail')) 0 :=
            f1_domainAt_ofForms hdom0 hforms _
          refine Thread.silent 0 (cellFold (h'.timingCell 0) lst) hownTu hinstrTu ?_ hdom hth'
          exact Silent.jump head
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev tu lst hu hpc hlst hpend
    have hat := f1BInv_atJoin ht (M.code p).joinAt
    obtain ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA, -⟩ := hat
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ | ⟨pp, h0, -, -, -⟩ |
      ⟨pp, h0, -, -, -⟩
    · obtain (⟨hpcx, rins⟩ | ⟨hpcx, rins⟩) := hInstr t.pc ins hins
      · subst rins
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = head := by rw [hpc, hpcx]
        have hinstrTu : (M.code p).instr tu.pc = some (.send 0 0 lbl ch false none) := by
          rw [hpcTu, hInstrF]
          simp only [↓reduceIte]
        have hatu := f1BInv_atJoin hu (M.code p).joinAt
        obtain ⟨hregTu, hlabTu, hrelTu, hcapTu, hcapLabTu, hmsgTu, hmsgLabTu, hctlTu, -⟩ := hatu
        have hsuccInvX : f1BInv head lbl ch
            { t' with owed := some ⟨.send 0 0 lbl ch false none,
              t.view (.send 0 0 lbl ch false none),
              t.touchOf t' (.send 0 0 lbl ch false none), h.timingCell dm, w, false⟩ } := by
          cases hem with
          | send q0 ppay lb ch0 rel auth ai hA =>
            exact ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA,
              Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show t.pc + 1 = head + 1; rw [hpcx]⟩)⟩
        have hsuccInv : f1BInv head lbl ch
            { (tu.atJoin (M.code p).joinAt).next with
              owed := some ⟨.send 0 0 lbl ch false none, tu.view (.send 0 0 lbl ch false none),
                tu.touchOf (tu.atJoin (M.code p).joinAt).next (.send 0 0 lbl ch false none),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
          ⟨hregTu, hlabTu, hrelTu, hcapTu, hcapLabTu, hmsgTu, hmsgLabTu, hctlTu,
            Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show tu.pc + 1 = head + 1; rw [hpc, hpcx]⟩)⟩
        have hpend' : PendCorr (h'.timingCell 0)
            { t' with owed := some ⟨.send 0 0 lbl ch false none,
                t.view (.send 0 0 lbl ch false none),
                t.touchOf t' (.send 0 0 lbl ch false none), h.timingCell dm, w, false⟩ }
            { (tu.atJoin (M.code p).joinAt).next with
              owed := some ⟨.send 0 0 lbl ch false none, tu.view (.send 0 0 lbl ch false none),
                tu.touchOf (tu.atJoin (M.code p).joinAt).next (.send 0 0 lbl ch false none),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ }
            (lst ++ [f1SendEv lbl ch]) :=
          Or.inr ⟨_, _, rfl, rfl, rfl, rfl,
            (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
              (e := f1SendEv lbl ch) rfl).symm, rfl⟩
        have hlst' : ∀ e ∈ lst ++ [f1SendEv lbl ch], f1YEvForm lbl ch qlab e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlst e he
          · simp only [List.mem_singleton] at he
            subst he
            exact Or.inl rfl
        obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
          hcrash'⟩ :=
          ih hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [f1SendEv lbl ch])
            hsuccInv (by
              cases hem with
              | send q0 ppay lb ch0 rel auth ai hA =>
                show tu.pc + 1 = t.pc + 1
                rw [hpc]) hlst' hpend'
        have heq : (lst ++ [f1SendEv lbl ch]) ++ tail' = lst ++ f1SendEv lbl ch :: tail' :=
          List.append_assoc lst [f1SendEv lbl ch] tail'
        rw [heq, List.length_append, List.length_singleton] at hth'
        rw [heq] at hpendEnd
        rw [heq] at hsurv'
        have hsurv : threadSurvEvs (lst ++ f1SendEv lbl ch :: tail') 0 =
            threadSurvEvs lst 0 ++ ((i, e) :: evs).filterMap (fun p => threadSurvEv 0 p.2) := by
          have hevEq : threadSurvEv 0 e = some (f1SendEv lbl ch) := by
            cases hem with
            | send q0 ppay lb ch0 rel auth ai hA =>
              have hai : ai = none := hA
              have hctlLabA : (t.atJoin (M.code p).joinAt).ctlLab = 0 := by
                simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
              simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, hregA 0, hlabA 0,
                hctlLabA, hrelA 0, hai, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_false,
                joinLabel, Nat.or_zero, Nat.zero_or, f1SendEv, and_true, true_and]
          have hsingle : threadSurvEvs [f1SendEv lbl ch] 0 = [f1SendEv lbl ch] := by
            simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil,
              Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, f1SendEv, ↓reduceIte, ite_true, ite_false,
              Bool.true_eq_false, List.nil_append, List.cons_append, List.append_nil,
              Option.toList_some, Option.toList_none, and_true, true_and]
          have happend : threadSurvEvs (lst ++ [f1SendEv lbl ch]) 0 =
              threadSurvEvs lst 0 ++ [f1SendEv lbl ch] := by
            rw [threadSurvEvs_append, hsingle]
          rw [hsurv', happend, List.filterMap_cons, hevEq]
          simp only [Option.toList_some, List.append_assoc] <;> rfl
        have hcrashCorr : ∀ e' ∈ f1SendEv lbl ch :: tail', e' = .crash →
            ∃ p ∈ (i, e) :: evs, p.2 = .crash := by
          intro e' he hcrash
          cases he with
          | head =>
            simp only [f1SendEv, reduceCtorEq] at hcrash
          | tail _ he =>
            obtain ⟨p, hp, hp2⟩ := hcrash' e' he hcrash
            exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
        refine ⟨f1SendEv lbl ch :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv,
          hcrashCorr⟩
        · have hforms : ∀ e ∈ lst ++ f1SendEv lbl ch :: tail', f1YEvForm lbl ch qlab e := by
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact hlst e he
            · cases he with
              | head => exact Or.inl rfl
              | tail _ he => exact hforms' e he
          have hdom : (Execution.ofList (lst ++ f1SendEv lbl ch :: tail') (M.initDom p) none).DomainAt
              0 lst.length 0 :=
            f1_domainAt_ofForms hdom0 hforms _
          have hemits := f1_emits_send (C := M.code p) (y :=
            Execution.ofList (lst ++ f1SendEv lbl ch :: tail') (M.initDom p) none) (h' := h') hu
            (cellFold (h'.timingCell 0) lst) lst.length
          exact Thread.emit 0 (cellFold (h'.timingCell 0) lst) hownTu hinstrTu hemits hdom hth'
        · intro e he
          cases he with
          | head => exact Or.inl rfl
          | tail _ he => exact hforms' e he
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hev tu lst huTu hpc hlst hpend
    exact f1_simTickStep hc hrecv hown htk ih ht hev tu lst huTu hpc hlst hpend
  | @touch t p i evs hown htk _ ih =>
    intro ht hev tu lst huTu hpc hlst hpend
    exact f1_simTouchStep hc hrecv hown htk ih ht hev tu lst huTu hpc hlst hpend
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hsub ih =>
    intro ht hev tu lst hu hpc hlst hpend
    obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
      hcrash'⟩ :=
      ih ht (fun p hp => hev p (List.mem_cons_of_mem _ hp)) tu lst hu hpc hlst hpend
    refine ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, ?_, ?_⟩
    · have hhead : threadSurvEv 0 (.spec 0 pc n (h.timingCell dm) w sc ds) = none := by
        simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false,
          Bool.true_eq_false, and_false, and_true, true_and]
      rw [hsurv', List.filterMap_cons, hhead]
    · intro e he hcrash
      obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
      exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro ht _ _ _ _ _ _ _
    obtain (hpc | hpc) := f1BInv_pc ht
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩) := hInstr t.pc .stop hins
      · cases rins
      · omega
    · obtain (⟨hpc', rins⟩ | ⟨-, rins⟩) := hInstr t.pc .stop hins
      · omega
      · cases rins
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht _ _ _ _ _ _ _
    obtain (hpc | hpc) := f1BInv_pc ht
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩) := hInstr t.pc .stop hins
      · cases rins
      · omega
    · obtain (⟨hpc', rins⟩ | ⟨-, rins⟩) := hInstr t.pc .stop hins
      · omega
      · cases rins
  | @answer t i m evs _ ih =>
    intro ht hev tu lst hu hpc hlst hpend
    have hmrecv : m.label = qlab m.qid ∧ m.payload < 2 ^ 64 :=
      hrecv m ⟨i, hev (i, .recv 0 m) List.mem_cons_self⟩
    have hpend' : PendCorr (h'.timingCell 0) t tu (lst ++ [.recv 0 m]) := by
      rcases hpend with ⟨h1, h2⟩ | ⟨p, p', hox, hou, hie, hte, hwe, hce⟩
      · exact Or.inl ⟨h1, h2⟩
      · refine Or.inr ⟨p, p', hox, hou, hie, hte, ?_, hce⟩
        exact hwe.trans (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
          (e := .recv 0 m) rfl).symm
    have hlst' : ∀ e ∈ lst ++ [.recv 0 m], f1YEvForm lbl ch qlab e := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hlst e he
      · simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hmrecv.1, hmrecv.2⟩)))
    obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
      hcrash'⟩ :=
      ih ht (fun p hp => hev p (List.mem_cons_of_mem _ hp)) tu (lst ++ [.recv 0 m]) hu hpc
        hlst' hpend'
    have heq : (lst ++ [.recv 0 m]) ++ tail' = lst ++ .recv 0 m :: tail' :=
      List.append_assoc lst [.recv 0 m] tail'
    rw [heq, List.length_append, List.length_singleton] at hth'
    rw [heq] at hpendEnd
    rw [heq] at hsurv'
    have hsurv : threadSurvEvs (lst ++ .recv 0 m :: tail') 0 =
        threadSurvEvs lst 0 ++ ((i, .recv 0 m) :: evs).filterMap (fun p => threadSurvEv 0 p.2) := by
      have hsingle : threadSurvEvs [.recv 0 m] 0 = [.recv 0 m] := by
        simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
          Option.toList_none, and_true, true_and]
      have happend : threadSurvEvs (lst ++ [.recv 0 m]) 0 =
          threadSurvEvs lst 0 ++ [.recv 0 m] := by
        rw [threadSurvEvs_append, hsingle]
      have hhead : threadSurvEv 0 (.recv 0 m) = some (.recv 0 m) := by
        simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
          ite_false, Bool.true_eq_false, and_true, true_and]
      rw [hsurv', happend, List.filterMap_cons, hhead]
      simp only [Option.toList_some, List.append_assoc] <;> rfl
    have hcrashCorr : ∀ e ∈ .recv 0 m :: tail', e = .crash →
        ∃ p ∈ (i, .recv 0 m) :: evs, p.2 = .crash := by
      intro e he hcrash
      cases he with
      | head => cases hcrash
      | tail _ he =>
        obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
        exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
    refine ⟨.recv 0 m :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
    · exact @Thread.answer (Execution.ofList (lst ++ .recv 0 m :: tail') (M.initDom p) none)
        (M.code p) h' 0 tu lst.length m (idxList (lst.length + 1) tail') hth'
    · intro e he
      cases he with
      | head => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hmrecv.1, hmrecv.2⟩)))
      | tail _ he => exact hforms' e he
  | @crash t i evs _ ih =>
    intro _ hev tu lst _ _ hlst _
    have hlst' : ∀ e ∈ lst ++ [.crash], f1YEvForm lbl ch qlab e := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hlst e he
      · simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
      hcrash'⟩ :=
      ih (f1BInv_init hentry 0) (fun p hp => hev p (List.mem_cons_of_mem _ hp))
        (TCtl.init (M.code p) 0) (lst ++ [.crash]) (f1BInv_init hentry 0) rfl hlst'
        (Or.inl ⟨rfl, rfl⟩)
    have heq : (lst ++ [.crash]) ++ tail' = lst ++ .crash :: tail' :=
      List.append_assoc lst [.crash] tail'
    rw [heq, List.length_append, List.length_singleton] at hth'
    rw [heq] at hpendEnd
    rw [heq] at hsurv'
    have hsurv : threadSurvEvs (lst ++ .crash :: tail') 0 =
        threadSurvEvs lst 0 ++ ((i, .crash) :: evs).filterMap (fun p => threadSurvEv 0 p.2) := by
      have hsingle : threadSurvEvs [.crash] 0 = [] := by
        simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false, and_false,
          and_true, true_and, List.nil_append, List.append_nil, Option.toList_some,
          Option.toList_none]
      have happend : threadSurvEvs (lst ++ [.crash]) 0 = threadSurvEvs lst 0 := by
        rw [threadSurvEvs_append, hsingle]
        simp only [List.append_nil]
      have hhead : threadSurvEv 0 (.crash) = none := by
        simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false,
          Bool.true_eq_false, and_false, and_true, true_and, Bool.false_and, false_and]
      rw [hsurv', happend, List.filterMap_cons, hhead]
    have hcrashCorr : ∀ e ∈ .crash :: tail', e = .crash →
        ∃ p ∈ (i, .crash) :: evs, p.2 = .crash := by
      intro e he hcrash
      cases he with
      | head => exact ⟨(i, .crash), List.mem_cons_self, rfl⟩
      | tail _ he =>
        obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
        exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
    refine ⟨.crash :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
    · exact @Thread.crash (Execution.ofList (lst ++ .crash :: tail') (M.initDom p) none)
        (M.code p) h' 0 tu lst.length (idxList (lst.length + 1) tail') hth'
    · intro e he
      cases he with
      | head => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | tail _ he => exact hforms' e he
  | @glitch t i r v hgl evs hg hown _ ih =>
    intro _ _ _ _ _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.FamB4
