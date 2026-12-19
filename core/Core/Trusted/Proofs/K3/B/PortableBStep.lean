module

public import Core.Trusted.Proofs.K3.B.PortableBSim
public import Core.Trusted.Proofs.K3.B.NoiseB
public import Core.Trusted.Proofs.K3.A.PortableA
public import Core.Trusted.Proofs.K3.A.ReplayA
public import Core.Trusted.Proofs.K3.B.PortableBSteps

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The replay simulation for portability over machine B at `p0` (assignment K3-B5): a thread of
  context `0` at `p0` under hardware `h` is replayed under hardware `h'` by induction on its
  `Thread` derivation, keeping the send, the tick (with the new duration), the touch (with the
  new touch), answers and crashes, and dropping transient runs; the pending tick of the replay
  owes the timing-cell state the built list has reached, which the answers and the send itself
  leave unchanged. Every other context does nothing but crash in `x` and nothing in the replay
  (its events are all of context `0` or crashes, already untimed-invisible).
-/

/-- The portability simulation over machine B at `p0`. -/
theorem simThread {x : Execution} {h h' : Hw} (hc : h.cpuFaults = false)
    (hrecv : ∀ m : Message, (∃ i, x.event i = some (.recv 0 m)) →
      m.label = 0 ∧ m.payload < 2 ^ 64) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M0.code p0) h 0 t evs → BInv t →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      ∀ (tu : TCtl) (lst : List Ev), BInv tu → tu.pc = t.pc →
        (∀ e ∈ lst, YEvForm e) → PendCorr (h'.timingCell 0) t tu lst →
        ∃ (tail : List Ev) (tu' tEnd : TCtl),
          Thread (Execution.ofList (lst ++ tail) (M0.initDom p0) none) (M0.code p0) h' 0 tu
            (idxList lst.length tail) ∧
          (∀ e ∈ tail, YEvForm e) ∧ BInv tu' ∧ BInv tEnd ∧ tu'.pc = tEnd.pc ∧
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
    have hat := bInv_atJoin ht (M0.code p0).joinAt
    obtain ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA, -⟩ := hat
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpcx, rins⟩ | ⟨hpcx, rins⟩ | ⟨hpcx, rins⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := hctlA
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = 3 := by rw [hpc, hpcx]
        have hinstrTu : (M0.code p0).instr tu.pc = some (.const 0 0) := by
          rw [hpcTu, p0_code_instr]
          simp only [↓reduceIte]
        cases hs with
        | const r v =>
          have hctlTu : (tu.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hu.2.2.2.2.2.2.2.1, List.filter_nil]
          have hsuccInv : BInv { ((tu.atJoin (M0.code p0).joinAt).put 0 0
                (tu.atJoin (M0.code p0).joinAt).ctlLab).next with
              owed := some ⟨.const 0 0, tu.view (.const 0 0),
                tu.touchOf ((tu.atJoin (M0.code p0).joinAt).put 0 0
                  (tu.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
            ⟨fun r => by
              show (if r = 0 then 0 % 2 ^ 64 else tu.reg r) = 0
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte, Nat.zero_mod]
              · rw [if_neg hr]
                exact hu.1 r,
            fun r => by
              show (if r = 0 then (tu.atJoin (M0.code p0).joinAt).ctlLab else tu.lab r) = 0
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte, TCtl.ctlLab, hctlTu, List.foldl_nil]
              · rw [if_neg hr]
                exact hu.2.1 r,
            fun r => by
              show (if r = 0 then false else tu.rel r) = false
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte]
              · rw [if_neg hr]
                exact hu.2.2.1 r,
            hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hctlTu,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl,
                by show tu.pc + 1 = 4; rw [hpcTu]⟩)))))⟩
          have hpend' : PendCorr (h'.timingCell 0)
              { ((t.atJoin (M0.code p0).joinAt).put 0 0
                  (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                owed := some ⟨.const 0 0, t.view (.const 0 0),
                  t.touchOf ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  h.timingCell dm, w, false⟩ }
              { ((tu.atJoin (M0.code p0).joinAt).put 0 0
                  (tu.atJoin (M0.code p0).joinAt).ctlLab).next with
                owed := some ⟨.const 0 0, tu.view (.const 0 0),
                  tu.touchOf ((tu.atJoin (M0.code p0).joinAt).put 0 0
                    (tu.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } lst :=
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
            hcrash'⟩ :=
            ih ⟨fun r => by
                show (if r = 0 then 0 % 2 ^ 64 else t.reg r) = 0
                by_cases hr : r = 0
                · subst hr
                  simp only [↓reduceIte, Nat.zero_mod]
                · rw [if_neg hr]
                  exact hreg r,
              fun r => by
                show (if r = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab else t.lab r) = 0
                by_cases hr : r = 0
                · subst hr
                  simp only [↓reduceIte, TCtl.ctlLab, hctl', List.foldl_nil]
                · rw [if_neg hr]
                  exact hlab r,
              fun r => by
                show (if r = 0 then false else t.rel r) = false
                by_cases hr : r = 0
                · subst hr
                  simp only [↓reduceIte]
                · rw [if_neg hr]
                  exact hrel r,
              hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl,
                by show t.pc + 1 = 4; rw [hpcx]⟩)))))⟩ hev _ lst hsuccInv (by show tu.pc + 1 = t.pc + 1; rw [hpc])
              hlst hpend'
          refine ⟨tail', tu'', tEnd, ?_, hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
            hcrash'⟩
          have hforms : ∀ e ∈ lst ++ tail', YEvForm e :=
            fun e he => (List.mem_append.mp he).elim (hlst e) (hforms' e)
          have hdom : (Execution.ofList (lst ++ tail') (M0.initDom p0) none).DomainAt 0
              (nextIndex (Execution.ofList (lst ++ tail') (M0.initDom p0) none)
                (idxList lst.length tail')) 0 :=
            domainAt_ofForms hforms _
          refine Thread.silent 0 (cellFold (h'.timingCell 0) lst) hownTu hinstrTu ?_ hdom hth'
          exact Silent.const 0 0
      · rw [rins] at hs
        cases hs
      · subst rins
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := hctlA
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = 5 := by rw [hpc, hpcx]
        have hinstrTu : (M0.code p0).instr tu.pc = some (.jump 3) := by
          rw [hpcTu, p0_code_instr]
          simp only [show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega,
            ↓reduceIte, ↓reduceIte]
        cases hs with
        | jump k =>
          have hctlTu : (tu.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hu.2.2.2.2.2.2.2.1, List.filter_nil]
          have hsuccInv : BInv { { tu.atJoin (M0.code p0).joinAt with pc := 3 } with
              owed := some ⟨.jump 3, tu.view (.jump 3),
                tu.touchOf { tu.atJoin (M0.code p0).joinAt with pc := 3 } (.jump 3),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
            ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1,
              hu.2.2.2.2.2.2.1, hctlTu,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩
          have hpend' : PendCorr (h'.timingCell 0)
              { { t.atJoin (M0.code p0).joinAt with pc := 3 } with
                owed := some ⟨.jump 3, t.view (.jump 3),
                  t.touchOf { t.atJoin (M0.code p0).joinAt with pc := 3 } (.jump 3),
                  h.timingCell dm, w, false⟩ }
              { { tu.atJoin (M0.code p0).joinAt with pc := 3 } with
                owed := some ⟨.jump 3, tu.view (.jump 3),
                  tu.touchOf { tu.atJoin (M0.code p0).joinAt with pc := 3 } (.jump 3),
                  h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } lst :=
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
            hcrash'⟩ :=
            ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩ hev _ lst hsuccInv rfl
              hlst hpend'
          refine ⟨tail', tu'', tEnd, ?_, hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
            hcrash'⟩
          have hforms : ∀ e ∈ lst ++ tail', YEvForm e :=
            fun e he => (List.mem_append.mp he).elim (hlst e) (hforms' e)
          have hdom : (Execution.ofList (lst ++ tail') (M0.initDom p0) none).DomainAt 0
              (nextIndex (Execution.ofList (lst ++ tail') (M0.initDom p0) none)
                (idxList lst.length tail')) 0 :=
            domainAt_ofForms hforms _
          refine Thread.silent 0 (cellFold (h'.timingCell 0) lst) hownTu hinstrTu ?_ hdom hth'
          exact Silent.jump 3
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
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
    have hat := bInv_atJoin ht (M0.code p0).joinAt
    obtain ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA, -⟩ := hat
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpcx, rins⟩ | ⟨hpcx, rins⟩ | ⟨hpcx, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hem
        cases hem
      · subst rins
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = 4 := by rw [hpc, hpcx]
        have hinstrTu : (M0.code p0).instr tu.pc = some (.send 0 0 0 0 false none) := by
          rw [hpcTu, p0_code_instr]
          simp only [show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte, ↓reduceIte]
        have hatu := bInv_atJoin hu (M0.code p0).joinAt
        obtain ⟨hregTu, hlabTu, hrelTu, hcapTu, hcapLabTu, hmsgTu, hmsgLabTu, hctlTu, -⟩ := hatu
        have hsuccInvX : BInv
            { t' with owed := some ⟨.send 0 0 0 0 false none,
              t.view (.send 0 0 0 0 false none),
              t.touchOf t' (.send 0 0 0 0 false none), h.timingCell dm, w, false⟩ } := by
          cases hem with
          | send q0 p0 lb ch rel auth ai hA =>
            exact ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA,
              Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show t.pc + 1 = 5; rw [hpcx]⟩)⟩
        have hsuccInv : BInv
            { (tu.atJoin (M0.code p0).joinAt).next with
              owed := some ⟨.send 0 0 0 0 false none, tu.view (.send 0 0 0 0 false none),
                tu.touchOf (tu.atJoin (M0.code p0).joinAt).next (.send 0 0 0 0 false none),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
          ⟨hregTu, hlabTu, hrelTu, hcapTu, hcapLabTu, hmsgTu, hmsgLabTu, hctlTu,
            Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show tu.pc + 1 = 5; rw [hpc, hpcx]⟩)⟩
        have hpend' : PendCorr (h'.timingCell 0)
            { t' with owed := some ⟨.send 0 0 0 0 false none,
                t.view (.send 0 0 0 0 false none),
                t.touchOf t' (.send 0 0 0 0 false none), h.timingCell dm, w, false⟩ }
            { (tu.atJoin (M0.code p0).joinAt).next with
              owed := some ⟨.send 0 0 0 0 false none, tu.view (.send 0 0 0 0 false none),
                tu.touchOf (tu.atJoin (M0.code p0).joinAt).next (.send 0 0 0 0 false none),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ }
            (lst ++ [sendEvN]) :=
          Or.inr ⟨_, _, rfl, rfl, rfl, rfl,
            (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst) (e := sendEvN)
              rfl).symm, rfl⟩
        have hlst' : ∀ e ∈ lst ++ [sendEvN], YEvForm e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlst e he
          · simp only [List.mem_singleton] at he
            subst he
            exact Or.inl rfl
        obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
          hcrash'⟩ :=
          ih hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [sendEvN])
            hsuccInv (by
              cases hem with
              | send q0 p0 lb ch rel auth ai hA =>
                show tu.pc + 1 = t.pc + 1
                rw [hpc]) hlst' hpend'
        have heq : (lst ++ [sendEvN]) ++ tail' = lst ++ sendEvN :: tail' :=
          List.append_assoc lst [sendEvN] tail'
        rw [heq, List.length_append, List.length_singleton] at hth'
        rw [heq] at hpendEnd
        rw [heq] at hsurv'
        have hsurv : threadSurvEvs (lst ++ sendEvN :: tail') 0 =
            threadSurvEvs lst 0 ++ ((i, e) :: evs).filterMap (fun p => threadSurvEv 0 p.2) := by
          have hevEq : threadSurvEv 0 e = some sendEvN := by
            cases hem with
            | send q0 p0 lb ch rel auth ai hA =>
              have hai : ai = none := hA
              have hctlLabA : (t.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
                simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
              simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, hregA 0, hlabA 0,
                hctlLabA, hrelA 0, hai, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_false,
                joinLabel, Nat.or_zero, Nat.zero_or, sendEvN, and_true, true_and]
          have hsingle : threadSurvEvs [sendEvN] 0 = [sendEvN] := by
            simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil,
              Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, sendEvN, ↓reduceIte, ite_true, ite_false,
              Bool.true_eq_false, List.nil_append, Option.toList_some, Option.toList_none,
              and_true, true_and]
          have happend : threadSurvEvs (lst ++ [sendEvN]) 0 =
              threadSurvEvs lst 0 ++ [sendEvN] := by
            rw [threadSurvEvs_append, hsingle]
          rw [hsurv', happend, List.filterMap_cons, hevEq]
          simp only [Option.toList_some, List.append_assoc] <;> rfl
        have hcrashCorr : ∀ e' ∈ sendEvN :: tail', e' = .crash →
            ∃ p ∈ (i, e) :: evs, p.2 = .crash := by
          intro e' he hcrash
          cases he with
          | head =>
            simp only [sendEvN, reduceCtorEq] at hcrash
          | tail _ he =>
            obtain ⟨p, hp, hp2⟩ := hcrash' e' he hcrash
            exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
        refine ⟨sendEvN :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv,
          hcrashCorr⟩
        · have hforms : ∀ e ∈ lst ++ sendEvN :: tail', YEvForm e := by
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact hlst e he
            · cases he with
              | head => exact Or.inl rfl
              | tail _ he => exact hforms' e he
          have hdom : (Execution.ofList (lst ++ sendEvN :: tail') (M0.initDom p0) none).DomainAt
              0 lst.length 0 :=
            domainAt_ofForms hforms _
          have hemits := emits_send_binv (y :=
            Execution.ofList (lst ++ sendEvN :: tail') (M0.initDom p0) none) (h' := h') hu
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
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hev tu lst huTu hpc hlst hpend
    exact simTickStep hc hrecv hown htk ih ht hev tu lst huTu hpc hlst hpend
  | @touch t p i evs hown htk _ ih =>
    intro ht hev tu lst huTu hpc hlst hpend
    exact simTouchStep hc hrecv hown htk ih ht hev tu lst huTu hpc hlst hpend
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
    obtain (hpc | hpc | hpc) := bInv_pc ht
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins <;>
        cases rins
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht _ _ _ _ _ _ _
    obtain (hpc | hpc | hpc) := bInv_pc ht
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins <;>
        cases rins
  | @answer t i m evs _ ih =>
    intro ht hev tu lst hu hpc hlst hpend
    have hmrecv : m.label = 0 ∧ m.payload < 2 ^ 64 :=
      hrecv m ⟨i, hev (i, .recv 0 m) List.mem_cons_self⟩
    have hpend' : PendCorr (h'.timingCell 0) t tu (lst ++ [.recv 0 m]) := by
      rcases hpend with ⟨h1, h2⟩ | ⟨p, p', hox, hou, hie, hte, hwe, hce⟩
      · exact Or.inl ⟨h1, h2⟩
      · refine Or.inr ⟨p, p', hox, hou, hie, hte, ?_, hce⟩
        exact hwe.trans (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
          (e := .recv 0 m) rfl).symm
    have hlst' : ∀ e ∈ lst ++ [.recv 0 m], YEvForm e := by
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
    · exact @Thread.answer (Execution.ofList (lst ++ .recv 0 m :: tail') (M0.initDom p0) none)
        (M0.code p0) h' 0 tu lst.length m (idxList (lst.length + 1) tail') hth'
    · intro e he
      cases he with
      | head => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hmrecv.1, hmrecv.2⟩)))
      | tail _ he => exact hforms' e he
  | @crash t i evs _ ih =>
    intro _ hev tu lst _ _ hlst _
    have hlst' : ∀ e ∈ lst ++ [.crash], YEvForm e := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hlst e he
      · simp only [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
      hcrash'⟩ :=
      ih (bInv_init 0) (fun p hp => hev p (List.mem_cons_of_mem _ hp))
        (TCtl.init (M0.code p0) 0) (lst ++ [.crash]) (bInv_init 0) rfl hlst'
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
    · exact @Thread.crash (Execution.ofList (lst ++ .crash :: tail') (M0.initDom p0) none)
        (M0.code p0) h' 0 tu lst.length (idxList (lst.length + 1) tail') hth'
    · intro e he
      cases he with
      | head => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | tail _ he => exact hforms' e he
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _ _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal
