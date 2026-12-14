module

public import Core.Trusted.Proofs.K3.B.PortableBSim
public import Core.Trusted.Proofs.K3.B.NoiseB
public import Core.Trusted.Proofs.K3.A.PortableA
public import Core.Trusted.Proofs.K3.A.ReplayA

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

/-- An event the replay builds: the send, a tick, a touch, an answer at label `0` with a word
    payload, or a crash. -/
def YEvForm (e : Ev) : Prop :=
  e = sendEvN ∨ (∃ d, e = .tick 0 d) ∨ (∃ cell w, e = .touch 0 cell w) ∨
    (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ e = .crash

/-- Correspondence of the owed tick of an original control and a replayed one over the built
    list `lst` on timing cell `cell'`: both owe nothing, or both owe the same instruction with
    the same ticked flag, the replayed pending charged to the state `lst` has reached. -/
def PendCorr (cell' : Nat) (t tu : TCtl) (lst : List Ev) : Prop :=
  (t.owed = none ∧ tu.owed = none) ∨
  (∃ p p', t.owed = some p ∧ tu.owed = some p' ∧ p.ins = p'.ins ∧ p.ticked = p'.ticked ∧
    p'.w = cellFold cell' lst ∧ p'.cell = cell')

/-- A built event is no domain switch and no spawn. -/
theorem yEvForm_ne {e : Ev} (h : YEvForm e) :
    (∀ c d, e ≠ Ev.switchDomain c d) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  rcases h with rfl | ⟨d, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl <;>
    refine ⟨fun c d hcontra => ?_, fun c c' d hcontra => ?_⟩ <;> cases hcontra

/-- Context `0` is in domain `0` at every index of an execution built from a list of built
    events. -/
theorem domainAt_ofForms {evs : List Ev} (hforms : ∀ e ∈ evs, YEvForm e) (i : Nat) :
    (Execution.ofList evs (M0.initDom p0) none).DomainAt 0 i 0 :=
  domainAt_p0_ofList (fun i e hi => yEvForm_ne (hforms e (List.mem_of_getElem? hi))) i

/-- The send of an invariant control emits the plain send event. -/
theorem emits_send_binv {y : Execution} {h' : Hw} {tu : TCtl} (hu : BInv tu) (w i : Nat) :
    Emits y h' (fun ins' => h'.dur ins' w ((tu.atJoin (M0.code p0).joinAt).view ins')) 0 i
      (tu.atJoin (M0.code p0).joinAt) (.send 0 0 0 0 false none) sendEvN
      ((tu.atJoin (M0.code p0).joinAt).next) := by
  obtain ⟨hreg, hlab, hrel, -, -, -, -, hctl, -⟩ := bInv_atJoin hu (M0.code p0).joinAt
  have hctlLab : (tu.atJoin (M0.code p0).joinAt).ctlLab = 0 := by
    simp only [TCtl.ctlLab, hctl, List.foldl_nil]
  have hem := Emits.send (x := y) (hw := h')
    (dur := fun ins' => h'.dur ins' w ((tu.atJoin (M0.code p0).joinAt).view ins')) (c := 0)
    (i := i) (t := tu.atJoin (M0.code p0).joinAt) 0 0 0 0 false none none rfl
  simpa only [hreg 0, hlab 0, hctlLab, hrel 0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    ite_false, joinLabel, Nat.or_zero, Nat.zero_or, sendEvN] using hem

/-- The tick of a list built so far, read off its prefix in the final execution. -/
theorem uarchAt_append_take {L tail : List Ev} {cell : Nat} :
    (Execution.ofList (L ++ tail) (M0.initDom p0) none).uarchAt L.length cell =
      cellFold cell L := by
  rw [uarchAt_ofList_take]
  have htake : (L ++ tail).take L.length = L := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [htake]
  rfl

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
      ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpcx, rins⟩ | ⟨hpcx, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := hctlA
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = 1 := by rw [hpc, hpcx]
        have hinstrTu : (M0.code p0).instr tu.pc = some (.jump 0) := by
          rw [hpcTu, p0_code_instr]
          simp only [show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
        cases hs with
        | jump k =>
          have hctlTu : (tu.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hu.2.2.2.2.2.2.2.1, List.filter_nil]
          have hsuccInv : BInv { { tu.atJoin (M0.code p0).joinAt with pc := 0 } with
              owed := some ⟨.jump 0, tu.view (.jump 0),
                tu.touchOf { tu.atJoin (M0.code p0).joinAt with pc := 0 } (.jump 0),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
            ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1,
              hu.2.2.2.2.2.2.1, hctlTu,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩
          have hpend' : PendCorr (h'.timingCell 0)
              { { t.atJoin (M0.code p0).joinAt with pc := 0 } with
                owed := some ⟨.jump 0, t.view (.jump 0),
                  t.touchOf { t.atJoin (M0.code p0).joinAt with pc := 0 } (.jump 0),
                  h.timingCell dm, w, false⟩ }
              { { tu.atJoin (M0.code p0).joinAt with pc := 0 } with
                owed := some ⟨.jump 0, tu.view (.jump 0),
                  tu.touchOf { tu.atJoin (M0.code p0).joinAt with pc := 0 } (.jump 0),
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
          exact Silent.jump 0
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
      ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpcx, rins⟩ | ⟨hpcx, rins⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        have hownTu : tu.owed = none := by
          rcases hpend with ⟨-, h2⟩ | ⟨px, p', h1, -, -, -, -, -⟩
          · exact h2
          · rw [hown] at h1
            cases h1
        have hpcTu : tu.pc = 0 := by rw [hpc, hpcx]
        have hinstrTu : (M0.code p0).instr tu.pc = some (.send 0 0 0 0 false none) := by
          rw [hpcTu, p0_code_instr]
          simp only [↓reduceIte]
        have hatu := bInv_atJoin hu (M0.code p0).joinAt
        obtain ⟨hregTu, hlabTu, hrelTu, hcapTu, hcapLabTu, hmsgTu, hmsgLabTu, hctlTu, -⟩ := hatu
        have hsuccInvX : BInv
            { t' with owed := some ⟨.send 0 0 0 0 false none,
              t.view (.send 0 0 0 0 false none),
              t.touchOf t' (.send 0 0 0 0 false none), h.timingCell dm, w, false⟩ } := by
          cases hem with
          | send q0 p0 lb ch rel auth ai hA =>
            exact ⟨hregA, hlabA, hrelA, hcapA, hcapLabA, hmsgA, hmsgLabA, hctlA,
              Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show t.pc + 1 = 1; rw [hpcx]⟩)⟩
        have hsuccInv : BInv
            { (tu.atJoin (M0.code p0).joinAt).next with
              owed := some ⟨.send 0 0 0 0 false none, tu.view (.send 0 0 0 0 false none),
                tu.touchOf (tu.atJoin (M0.code p0).joinAt).next (.send 0 0 0 0 false none),
                h'.timingCell 0, cellFold (h'.timingCell 0) lst, false⟩ } :=
          ⟨hregTu, hlabTu, hrelTu, hcapTu, hcapLabTu, hmsgTu, hmsgLabTu, hctlTu,
            Or.inr (Or.inl ⟨_, rfl, rfl, rfl, by show tu.pc + 1 = 1; rw [hpc, hpcx]⟩)⟩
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
          simp only [Option.toList_some, List.append_assoc, List.cons_append]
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
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hev tu lst huTu hpc hlst hpend
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, hins, -, hpcx⟩ | ⟨pp, h0, -, htk0, -⟩ |
      ⟨pp, h0, hins, -, hpcx⟩ | ⟨pp, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨p', hoTu, hinsEq, htkEq, hwEq, hcellEq⟩ : ∃ p',
          tu.owed = some p' ∧ pp.ins = p'.ins ∧ pp.ticked = p'.ticked ∧
            p'.w = cellFold (h'.timingCell 0) lst ∧ p'.cell = h'.timingCell 0 := by
        rcases hpend with ⟨h1, -⟩ | ⟨px, p', hox, hou, hie, hte, hwe, hce⟩
        · rw [h1] at hown
          cases hown
        · have hpx : px = pp := Option.some.inj (hox.symm.trans h0)
          subst hpx
          exact ⟨p', hou, hie, hte, hwe, hce⟩
      set tickEv : Ev := .tick 0 (h'.dur p'.ins p'.w p'.view) with htickEvDef
      have hsuccInvX : BInv { t with owed := some { pp with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpcx⟩))⟩
      have hsuccInv : BInv { tu with owed := some { p' with ticked := true } } :=
        ⟨huTu.1, huTu.2.1, huTu.2.2.1, huTu.2.2.2.1, huTu.2.2.2.2.1, huTu.2.2.2.2.2.1,
          huTu.2.2.2.2.2.2.1, huTu.2.2.2.2.2.2.2.1,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [← hinsEq]; exact hins, rfl,
            by rw [hpc, hpcx]⟩))⟩
      have hpend' : PendCorr (h'.timingCell 0) { t with owed := some { pp with ticked := true } }
          { tu with owed := some { p' with ticked := true } } (lst ++ [tickEv]) :=
        Or.inr ⟨_, _, rfl, rfl, hinsEq, rfl,
          hwEq.trans (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
            (e := tickEv) rfl).symm, hcellEq⟩
      have hlst' : ∀ e ∈ lst ++ [tickEv], YEvForm e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hlst e he
        · simp only [List.mem_singleton] at he
          subst he
          exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, rfl⟩)
      obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
        hcrash'⟩ :=
        ih hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [tickEv])
          hsuccInv hpc hlst' hpend'
      have heq : (lst ++ [tickEv]) ++ tail' = lst ++ tickEv :: tail' :=
        List.append_assoc lst [tickEv] tail'
      rw [heq, List.length_append, List.length_singleton] at hth'
      rw [heq] at hpendEnd
      rw [heq] at hsurv'
      have hsurv : threadSurvEvs (lst ++ tickEv :: tail') 0 =
          threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pp.ins pp.w pp.view)) :: evs).filterMap (fun p => threadSurvEv 0 p.2) := by
        have hsingle : threadSurvEvs [tickEv] 0 = [.tick 0 0] := by
          rw [htickEvDef]
          simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
            Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
            List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
            Option.toList_none, and_true, true_and]
        have happend : threadSurvEvs (lst ++ [tickEv]) 0 =
            threadSurvEvs lst 0 ++ [.tick 0 0] := by
          rw [threadSurvEvs_append, hsingle]
        have hhead : threadSurvEv 0 (.tick 0 (h.dur pp.ins pp.w pp.view)) = some (.tick 0 0) := by
          simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
            ite_false, Bool.true_eq_false, and_true, true_and]
        rw [hsurv', happend, List.filterMap_cons, hhead]
        simp only [Option.toList_some, List.append_assoc, List.cons_append]
      have hcrashCorr : ∀ e ∈ tickEv :: tail', e = .crash → ∃ p ∈ (i, .tick 0 (h.dur pp.ins pp.w pp.view)) :: evs, p.2 = .crash := by
        intro e he hcrash
        cases he with
        | head =>
          rw [htickEvDef] at hcrash
          cases hcrash
        | tail _ he =>
          obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
          exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
      refine ⟨tickEv :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
      · have hforms : ∀ e ∈ lst ++ tickEv :: tail', YEvForm e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlst e he
          · cases he with
            | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, rfl⟩)
            | tail _ he => exact hforms' e he
        have htkTu : p'.ticked = false := htkEq.symm.trans htk
        have huarch : (Execution.ofList (lst ++ tickEv :: tail') (M0.initDom p0) none).uarchAt
            lst.length p'.cell = p'.w := by
          rw [hcellEq]
          show (Execution.ofList (lst ++ tickEv :: tail') (M0.initDom p0) none).uarchAt
            lst.length (h'.timingCell 0) = p'.w
          rw [uarchAt_append_take, ← hwEq]
        rw [htickEvDef]
        exact @Thread.tick (Execution.ofList (lst ++ tickEv :: tail') (M0.initDom p0) none)
          (M0.code p0) h' 0 tu p' lst.length (idxList (lst.length + 1) tail') hoTu htkTu huarch
          hth'
      · intro e he
        cases he with
        | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, rfl⟩)
        | tail _ he => exact hforms' e he
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨p', hoTu, hinsEq, htkEq, hwEq, hcellEq⟩ : ∃ p',
          tu.owed = some p' ∧ pp.ins = p'.ins ∧ pp.ticked = p'.ticked ∧
            p'.w = cellFold (h'.timingCell 0) lst ∧ p'.cell = h'.timingCell 0 := by
        rcases hpend with ⟨h1, -⟩ | ⟨px, p', hox, hou, hie, hte, hwe, hce⟩
        · rw [h1] at hown
          cases hown
        · have hpx : px = pp := Option.some.inj (hox.symm.trans h0)
          subst hpx
          exact ⟨p', hou, hie, hte, hwe, hce⟩
      set tickEv : Ev := .tick 0 (h'.dur p'.ins p'.w p'.view) with htickEvDef
      have hsuccInvX : BInv { t with owed := some { pp with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpcx⟩)))⟩
      have hsuccInv : BInv { tu with owed := some { p' with ticked := true } } :=
        ⟨huTu.1, huTu.2.1, huTu.2.2.1, huTu.2.2.2.1, huTu.2.2.2.2.1, huTu.2.2.2.2.2.1,
          huTu.2.2.2.2.2.2.1, huTu.2.2.2.2.2.2.2.1,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, by rw [← hinsEq]; exact hins, rfl,
            by rw [hpc, hpcx]⟩)))⟩
      have hpend' : PendCorr (h'.timingCell 0) { t with owed := some { pp with ticked := true } }
          { tu with owed := some { p' with ticked := true } } (lst ++ [tickEv]) :=
        Or.inr ⟨_, _, rfl, rfl, hinsEq, rfl,
          hwEq.trans (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
            (e := tickEv) rfl).symm, hcellEq⟩
      have hlst' : ∀ e ∈ lst ++ [tickEv], YEvForm e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hlst e he
        · simp only [List.mem_singleton] at he
          subst he
          exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, rfl⟩)
      obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
        hcrash'⟩ :=
        ih hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [tickEv])
          hsuccInv hpc hlst' hpend'
      have heq : (lst ++ [tickEv]) ++ tail' = lst ++ tickEv :: tail' :=
        List.append_assoc lst [tickEv] tail'
      rw [heq, List.length_append, List.length_singleton] at hth'
      rw [heq] at hpendEnd
      rw [heq] at hsurv'
      have hsurv : threadSurvEvs (lst ++ tickEv :: tail') 0 =
          threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pp.ins pp.w pp.view)) :: evs).filterMap (fun p => threadSurvEv 0 p.2) := by
        have hsingle : threadSurvEvs [tickEv] 0 = [.tick 0 0] := by
          rw [htickEvDef]
          simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
            Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
            List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
            Option.toList_none, and_true, true_and]
        have happend : threadSurvEvs (lst ++ [tickEv]) 0 =
            threadSurvEvs lst 0 ++ [.tick 0 0] := by
          rw [threadSurvEvs_append, hsingle]
        have hhead : threadSurvEv 0 (.tick 0 (h.dur pp.ins pp.w pp.view)) = some (.tick 0 0) := by
          simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
            ite_false, Bool.true_eq_false, and_true, true_and]
        rw [hsurv', happend, List.filterMap_cons, hhead]
        simp only [Option.toList_some, List.append_assoc, List.cons_append]
      have hcrashCorr : ∀ e ∈ tickEv :: tail', e = .crash → ∃ p ∈ (i, .tick 0 (h.dur pp.ins pp.w pp.view)) :: evs, p.2 = .crash := by
        intro e he hcrash
        cases he with
        | head =>
          rw [htickEvDef] at hcrash
          cases hcrash
        | tail _ he =>
          obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
          exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
      refine ⟨tickEv :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
      · have hforms : ∀ e ∈ lst ++ tickEv :: tail', YEvForm e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlst e he
          · cases he with
            | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, rfl⟩)
            | tail _ he => exact hforms' e he
        have htkTu : p'.ticked = false := htkEq.symm.trans htk
        have huarch : (Execution.ofList (lst ++ tickEv :: tail') (M0.initDom p0) none).uarchAt
            lst.length p'.cell = p'.w := by
          rw [hcellEq]
          show (Execution.ofList (lst ++ tickEv :: tail') (M0.initDom p0) none).uarchAt
            lst.length (h'.timingCell 0) = p'.w
          rw [uarchAt_append_take, ← hwEq]
        rw [htickEvDef]
        exact @Thread.tick (Execution.ofList (lst ++ tickEv :: tail') (M0.initDom p0) none)
          (M0.code p0) h' 0 tu p' lst.length (idxList (lst.length + 1) tail') hoTu htkTu huarch
          hth'
      · intro e he
        cases he with
        | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, rfl⟩)
        | tail _ he => exact hforms' e he
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t p i evs hown htk _ ih =>
    intro ht hev tu lst huTu hpc hlst hpend
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, -, htk0, -⟩ | ⟨pp, h0, -, -, hpcx⟩ |
      ⟨pp, h0, -, htk0, -⟩ | ⟨pp, h0, -, -, hpcx⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨p', hoTu, hinsEq, htkEq, hwEq, hcellEq⟩ : ∃ p',
          tu.owed = some p' ∧ pp.ins = p'.ins ∧ pp.ticked = p'.ticked ∧
            p'.w = cellFold (h'.timingCell 0) lst ∧ p'.cell = h'.timingCell 0 := by
        rcases hpend with ⟨h1, -⟩ | ⟨px, p', hox, hou, hie, hte, hwe, hce⟩
        · rw [h1] at hown
          cases hown
        · have hpx : px = pp := Option.some.inj (hox.symm.trans h0)
          subst hpx
          exact ⟨p', hou, hie, hte, hwe, hce⟩
      set touchEv : Ev := .touch 0 (h'.timingCell 0)
        (h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch) with htouchEvDef
      have hsuccInvX : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr hpcx⟩⟩
      have hsuccInv : BInv { tu with owed := none } :=
        ⟨huTu.1, huTu.2.1, huTu.2.2.1, huTu.2.2.2.1, huTu.2.2.2.2.1, huTu.2.2.2.2.2.1,
          huTu.2.2.2.2.2.2.1, huTu.2.2.2.2.2.2.2.1,
          Or.inl ⟨rfl, by rw [hpc, hpcx]; exact Or.inr rfl⟩⟩
      have hpend' : PendCorr (h'.timingCell 0) { t with owed := none }
          { tu with owed := none } (lst ++ [touchEv]) :=
        Or.inl ⟨rfl, rfl⟩
      have hlst' : ∀ e ∈ lst ++ [touchEv], YEvForm e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hlst e he
        · simp only [List.mem_singleton] at he
          subst he
          refine Or.inr (Or.inr (Or.inl ⟨h'.timingCell 0,
            h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch, rfl⟩))
      obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
        hcrash'⟩ :=
        ih hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [touchEv])
          hsuccInv hpc hlst' hpend'
      have heq : (lst ++ [touchEv]) ++ tail' = lst ++ touchEv :: tail' :=
        List.append_assoc lst [touchEv] tail'
      rw [heq, List.length_append, List.length_singleton] at hth'
      rw [heq] at hpendEnd
      rw [heq] at hsurv'
      have hsurv : threadSurvEvs (lst ++ touchEv :: tail') 0 =
          threadSurvEvs lst 0 ++ ((i, .touch 0 pp.cell
            (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) :: evs).filterMap
            (fun p => threadSurvEv 0 p.2) := by
        have hsingle : threadSurvEvs [touchEv] 0 = [] := by
          rw [htouchEvDef]
          simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
            Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false, and_false,
            and_true, true_and, List.nil_append, List.append_nil, Option.toList_some,
            Option.toList_none]
        have happend : threadSurvEvs (lst ++ [touchEv]) 0 = threadSurvEvs lst 0 := by
          rw [threadSurvEvs_append, hsingle]
          simp only [List.append_nil]
        have hhead : threadSurvEv 0 (.touch 0 pp.cell
            (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) = none := by
          simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false,
            Bool.true_eq_false, and_false, and_true, true_and]
        rw [hsurv', happend, List.filterMap_cons, hhead]
        simp only [Option.toList_none, List.append_nil]
      have hcrashCorr : ∀ e ∈ touchEv :: tail', e = .crash →
          ∃ p ∈ (i, .touch 0 pp.cell (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) :: evs,
            p.2 = .crash := by
        intro e he hcrash
        cases he with
        | head =>
          rw [htouchEvDef] at hcrash
          cases hcrash
        | tail _ he =>
          obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
          exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
      refine ⟨touchEv :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
      · have hforms : ∀ e ∈ lst ++ touchEv :: tail', YEvForm e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlst e he
          · cases he with
            | head =>
              refine Or.inr (Or.inr (Or.inl ⟨h'.timingCell 0,
                h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch, rfl⟩))
            | tail _ he => exact hforms' e he
        have htkTu : p'.ticked = true := htkEq.symm.trans htk
        have huarch : (Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none).uarchAt
            lst.length (h'.timingCell 0) = cellFold (h'.timingCell 0) lst :=
          uarchAt_append_take
        have hevEq : touchEv = .touch 0 p'.cell
            (h'.touch ((Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none).uarchAt
              lst.length p'.cell) p'.ins p'.touch) := by
          rw [htouchEvDef, hcellEq, huarch]
        convert @Thread.touch (Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none)
          (M0.code p0) h' 0 tu p' lst.length (idxList (lst.length + 1) tail') hoTu htkTu hth' using 2
        show (lst.length, touchEv) :: idxList (lst.length + 1) tail' =
          (lst.length, .touch 0 p'.cell
            (h'.touch ((Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none).uarchAt
              lst.length p'.cell) p'.ins p'.touch)) :: idxList (lst.length + 1) tail'
        conv_lhs => rw [hevEq]
      · intro e he
        cases he with
        | head =>
          refine Or.inr (Or.inr (Or.inl ⟨h'.timingCell 0,
            h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch, rfl⟩))
        | tail _ he => exact hforms' e he
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      obtain ⟨p', hoTu, hinsEq, htkEq, hwEq, hcellEq⟩ : ∃ p',
          tu.owed = some p' ∧ pp.ins = p'.ins ∧ pp.ticked = p'.ticked ∧
            p'.w = cellFold (h'.timingCell 0) lst ∧ p'.cell = h'.timingCell 0 := by
        rcases hpend with ⟨h1, -⟩ | ⟨px, p', hox, hou, hie, hte, hwe, hce⟩
        · rw [h1] at hown
          cases hown
        · have hpx : px = pp := Option.some.inj (hox.symm.trans h0)
          subst hpx
          exact ⟨p', hou, hie, hte, hwe, hce⟩
      set touchEv : Ev := .touch 0 (h'.timingCell 0)
        (h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch) with htouchEvDef
      have hsuccInvX : BInv { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpcx⟩⟩
      have hsuccInv : BInv { tu with owed := none } :=
        ⟨huTu.1, huTu.2.1, huTu.2.2.1, huTu.2.2.2.1, huTu.2.2.2.2.1, huTu.2.2.2.2.2.1,
          huTu.2.2.2.2.2.2.1, huTu.2.2.2.2.2.2.2.1,
          Or.inl ⟨rfl, by rw [hpc, hpcx]; exact Or.inl rfl⟩⟩
      have hpend' : PendCorr (h'.timingCell 0) { t with owed := none }
          { tu with owed := none } (lst ++ [touchEv]) :=
        Or.inl ⟨rfl, rfl⟩
      have hlst' : ∀ e ∈ lst ++ [touchEv], YEvForm e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hlst e he
        · simp only [List.mem_singleton] at he
          subst he
          refine Or.inr (Or.inr (Or.inl ⟨h'.timingCell 0,
            h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch, rfl⟩))
      obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
        hcrash'⟩ :=
        ih hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [touchEv])
          hsuccInv hpc hlst' hpend'
      have heq : (lst ++ [touchEv]) ++ tail' = lst ++ touchEv :: tail' :=
        List.append_assoc lst [touchEv] tail'
      rw [heq, List.length_append, List.length_singleton] at hth'
      rw [heq] at hpendEnd
      rw [heq] at hsurv'
      have hsurv : threadSurvEvs (lst ++ touchEv :: tail') 0 =
          threadSurvEvs lst 0 ++ ((i, .touch 0 pp.cell
            (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) :: evs).filterMap
            (fun p => threadSurvEv 0 p.2) := by
        have hsingle : threadSurvEvs [touchEv] 0 = [] := by
          rw [htouchEvDef]
          simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
            Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false, and_false,
            and_true, true_and, List.nil_append, List.append_nil, Option.toList_some,
            Option.toList_none]
        have happend : threadSurvEvs (lst ++ [touchEv]) 0 = threadSurvEvs lst 0 := by
          rw [threadSurvEvs_append, hsingle]
          simp only [List.append_nil]
        have hhead : threadSurvEv 0 (.touch 0 pp.cell
            (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) = none := by
          simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, ↓reduceIte, ite_true, ite_false,
            Bool.true_eq_false, and_false, and_true, true_and]
        rw [hsurv', happend, List.filterMap_cons, hhead]
        simp only [Option.toList_none, List.append_nil]
      have hcrashCorr : ∀ e ∈ touchEv :: tail', e = .crash →
          ∃ p ∈ (i, .touch 0 pp.cell (h.touch (x.uarchAt i pp.cell) pp.ins pp.touch)) :: evs,
            p.2 = .crash := by
        intro e he hcrash
        cases he with
        | head =>
          rw [htouchEvDef] at hcrash
          cases hcrash
        | tail _ he =>
          obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
          exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
      refine ⟨touchEv :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
      · have hforms : ∀ e ∈ lst ++ touchEv :: tail', YEvForm e := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlst e he
          · cases he with
            | head =>
              refine Or.inr (Or.inr (Or.inl ⟨h'.timingCell 0,
                h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch, rfl⟩))
            | tail _ he => exact hforms' e he
        have htkTu : p'.ticked = true := htkEq.symm.trans htk
        have huarch : (Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none).uarchAt
            lst.length (h'.timingCell 0) = cellFold (h'.timingCell 0) lst :=
          uarchAt_append_take
        have hevEq : touchEv = .touch 0 p'.cell
            (h'.touch ((Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none).uarchAt
              lst.length p'.cell) p'.ins p'.touch) := by
          rw [htouchEvDef, hcellEq, huarch]
        convert @Thread.touch (Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none)
          (M0.code p0) h' 0 tu p' lst.length (idxList (lst.length + 1) tail') hoTu htkTu hth' using 2
        show (lst.length, touchEv) :: idxList (lst.length + 1) tail' =
          (lst.length, .touch 0 p'.cell
            (h'.touch ((Execution.ofList (lst ++ touchEv :: tail') (M0.initDom p0) none).uarchAt
              lst.length p'.cell) p'.ins p'.touch)) :: idxList (lst.length + 1) tail'
        conv_lhs => rw [hevEq]
      · intro e he
        cases he with
        | head =>
          refine Or.inr (Or.inr (Or.inl ⟨h'.timingCell 0,
            h'.touch (cellFold (h'.timingCell 0) lst) p'.ins p'.touch, rfl⟩))
        | tail _ he => exact hforms' e he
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
      simp only [Option.toList_none, List.append_nil]
    · intro e he hcrash
      obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
      exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro ht _ _ _ _ _ _ _
    obtain (hpc | hpc) := bInv_pc ht
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩) := p0_code_instr_cases t.pc .stop hins
      · cases rins
      · omega
    · obtain (⟨hpc', rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins
      · omega
      · cases rins
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht _ _ _ _ _ _ _
    obtain (hpc | hpc) := bInv_pc ht
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩) := p0_code_instr_cases t.pc .stop hins
      · cases rins
      · omega
    · obtain (⟨hpc', rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases t.pc .stop hins
      · omega
      · cases rins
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
      simp only [Option.toList_some, List.append_assoc, List.cons_append]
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
      simp only [Option.toList_none, List.append_nil]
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
