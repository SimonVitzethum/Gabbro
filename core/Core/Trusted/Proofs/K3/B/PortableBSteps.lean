module
public import Core.Trusted.Proofs.K3.B.PortableBSim
public import Core.Trusted.Proofs.K3.A.ReplayA
@[expose] public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-!
  Step lemmas for the portability replay simulation over machine B at `p0` (assignment K3-B5),
  extracted from `simThread` in `PortableBStep`: each takes the induction hypothesis for the
  continuation derivation as a hypothesis and performs one thread step.
-/
/-- The tick step of the portability simulation: a pending instruction of the original thread,
    ticked under `h`, is ticked under `h'` with the duration the new hardware charges, the
    timing cell still standing at the state the built list has reached. -/
theorem simTickStep {x : Execution} {h h' : Hw} (hc : h.cpuFaults = false)
    (hrecv : ∀ m : Message, (∃ i, x.event i = some (.recv 0 m)) →
      m.label = 0 ∧ m.payload < 2 ^ 64)
    {t : TCtl} {pend : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (hown : t.owed = some pend) (htk : pend.ticked = false)
    (hsub : BInv { t with owed := some { pend with ticked := true } } →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      ∀ (tu : TCtl) (lst : List Ev), BInv tu →
        tu.pc = ({ t with owed := some { pend with ticked := true } } : TCtl).pc →
        (∀ e ∈ lst, YEvForm e) →
        PendCorr (h'.timingCell 0) { t with owed := some { pend with ticked := true } } tu lst →
        ∃ (tail : List Ev) (tu' tEnd : TCtl),
          Thread (Execution.ofList (lst ++ tail) (M0.initDom p0) none) (M0.code p0) h' 0 tu
            (idxList lst.length tail) ∧
          (∀ e ∈ tail, YEvForm e) ∧ BInv tu' ∧ BInv tEnd ∧ tu'.pc = tEnd.pc ∧
          PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
          threadSurvEvs (lst ++ tail) 0 =
            threadSurvEvs lst 0 ++ evs.filterMap (fun p => threadSurvEv 0 p.2) ∧
          ∀ e ∈ tail, e = .crash → ∃ p ∈ evs, p.2 = .crash)
    (ht : BInv t)
    (hev : ∀ p ∈ (i, .tick 0 (h.dur pend.ins pend.w pend.view) pend.ins.readsArrival) :: evs, x.event p.1 = some p.2)
    (tu : TCtl) (lst : List Ev) (huTu : BInv tu) (hpc : tu.pc = t.pc)
    (hlst : ∀ e ∈ lst, YEvForm e) (hpend : PendCorr (h'.timingCell 0) t tu lst) :
    ∃ (tail : List Ev) (tu' tEnd : TCtl),
      Thread (Execution.ofList (lst ++ tail) (M0.initDom p0) none) (M0.code p0) h' 0 tu
        (idxList lst.length tail) ∧
      (∀ e ∈ tail, YEvForm e) ∧ BInv tu' ∧ BInv tEnd ∧ tu'.pc = tEnd.pc ∧
      PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
      threadSurvEvs (lst ++ tail) 0 =
        threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pend.ins pend.w pend.view) pend.ins.readsArrival) :: evs).filterMap
          (fun p => threadSurvEv 0 p.2) ∧
      ∀ e ∈ tail, e = .crash →
        ∃ p ∈ (i, .tick 0 (h.dur pend.ins pend.w pend.view) pend.ins.readsArrival) :: evs, p.2 = .crash := by
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, hins, -, hpcx⟩ | ⟨pp, h0, -, htk0, -⟩ |
      ⟨pp, h0, hins, -, hpcx⟩ | ⟨pp, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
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
      set tickEv : Ev := .tick 0 (h'.dur p'.ins p'.w p'.view) p'.ins.readsArrival with htickEvDef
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
          exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
      obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
        hcrash'⟩ :=
        hsub hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [tickEv])
          hsuccInv hpc hlst' hpend'
      have heq : (lst ++ [tickEv]) ++ tail' = lst ++ tickEv :: tail' :=
        List.append_assoc lst [tickEv] tail'
      rw [heq, List.length_append, List.length_singleton] at hth'
      rw [heq] at hpendEnd
      rw [heq] at hsurv'
      have hsurv : threadSurvEvs (lst ++ tickEv :: tail') 0 =
          threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) :: evs).filterMap
            (fun p => threadSurvEv 0 p.2) := by
        have hsingle : threadSurvEvs [tickEv] 0 = [.tick 0 0 p'.ins.readsArrival] := by
          rw [htickEvDef]
          simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
            Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
            List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
            Option.toList_none, and_true, true_and]
        have happend : threadSurvEvs (lst ++ [tickEv]) 0 =
            threadSurvEvs lst 0 ++ [.tick 0 0 p'.ins.readsArrival] := by
          rw [threadSurvEvs_append, hsingle]
        have hhead : threadSurvEv 0 (.tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) = some (.tick 0 0 pp.ins.readsArrival) := by
          simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
            ite_false, Bool.true_eq_false, and_true, true_and]
        rw [hsurv', happend, List.filterMap_cons, hhead]
        simp only [Option.toList_some, List.append_assoc, ← hinsEq] <;> rfl
      have hcrashCorr : ∀ e ∈ tickEv :: tail', e = .crash →
          ∃ p ∈ (i, .tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) :: evs, p.2 = .crash := by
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
            | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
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
        | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
        | tail _ he => exact hforms' e he
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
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
      set tickEv : Ev := .tick 0 (h'.dur p'.ins p'.w p'.view) p'.ins.readsArrival with htickEvDef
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
          exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
      obtain ⟨tail', tu'', tEnd, hth', hforms', hu'', htEnd, hpcEnd, hpendEnd, hsurv',
        hcrash'⟩ :=
        hsub hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [tickEv])
          hsuccInv hpc hlst' hpend'
      have heq : (lst ++ [tickEv]) ++ tail' = lst ++ tickEv :: tail' :=
        List.append_assoc lst [tickEv] tail'
      rw [heq, List.length_append, List.length_singleton] at hth'
      rw [heq] at hpendEnd
      rw [heq] at hsurv'
      have hsurv : threadSurvEvs (lst ++ tickEv :: tail') 0 =
          threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) :: evs).filterMap
            (fun p => threadSurvEv 0 p.2) := by
        have hsingle : threadSurvEvs [tickEv] 0 = [.tick 0 0 p'.ins.readsArrival] := by
          rw [htickEvDef]
          simp only [threadSurvEvs, threadSurvEv, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
            Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
            List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
            Option.toList_none, and_true, true_and]
        have happend : threadSurvEvs (lst ++ [tickEv]) 0 =
            threadSurvEvs lst 0 ++ [.tick 0 0 p'.ins.readsArrival] := by
          rw [threadSurvEvs_append, hsingle]
        have hhead : threadSurvEv 0 (.tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) = some (.tick 0 0 pp.ins.readsArrival) := by
          simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
            ite_false, Bool.true_eq_false, and_true, true_and]
        rw [hsurv', happend, List.filterMap_cons, hhead]
        simp only [Option.toList_some, List.append_assoc, ← hinsEq] <;> rfl
      have hcrashCorr : ∀ e ∈ tickEv :: tail', e = .crash →
          ∃ p ∈ (i, .tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) :: evs, p.2 = .crash := by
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
            | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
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
        | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
        | tail _ he => exact hforms' e he
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk

/-- The touch step of the portability simulation: a ticked pending instruction of the original
    thread is discharged in the replay by its touch under the new hardware. -/
theorem simTouchStep {x : Execution} {h h' : Hw} (hc : h.cpuFaults = false)
    (hrecv : ∀ m : Message, (∃ i, x.event i = some (.recv 0 m)) →
      m.label = 0 ∧ m.payload < 2 ^ 64)
    {t : TCtl} {pend : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (hown : t.owed = some pend) (htk : pend.ticked = true)
    (hsub : BInv { t with owed := none } →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      ∀ (tu : TCtl) (lst : List Ev), BInv tu →
        tu.pc = ({ t with owed := none } : TCtl).pc →
        (∀ e ∈ lst, YEvForm e) →
        PendCorr (h'.timingCell 0) { t with owed := none } tu lst →
        ∃ (tail : List Ev) (tu' tEnd : TCtl),
          Thread (Execution.ofList (lst ++ tail) (M0.initDom p0) none) (M0.code p0) h' 0 tu
            (idxList lst.length tail) ∧
          (∀ e ∈ tail, YEvForm e) ∧ BInv tu' ∧ BInv tEnd ∧ tu'.pc = tEnd.pc ∧
          PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
          threadSurvEvs (lst ++ tail) 0 =
            threadSurvEvs lst 0 ++ evs.filterMap (fun p => threadSurvEv 0 p.2) ∧
          ∀ e ∈ tail, e = .crash → ∃ p ∈ evs, p.2 = .crash)
    (ht : BInv t)
    (hev : ∀ p ∈ (i, .touch 0 pend.cell
      (h.touch (x.uarchAt i pend.cell) pend.ins pend.touch)) :: evs, x.event p.1 = some p.2)
    (tu : TCtl) (lst : List Ev) (huTu : BInv tu) (hpc : tu.pc = t.pc)
    (hlst : ∀ e ∈ lst, YEvForm e) (hpend : PendCorr (h'.timingCell 0) t tu lst) :
    ∃ (tail : List Ev) (tu' tEnd : TCtl),
      Thread (Execution.ofList (lst ++ tail) (M0.initDom p0) none) (M0.code p0) h' 0 tu
        (idxList lst.length tail) ∧
      (∀ e ∈ tail, YEvForm e) ∧ BInv tu' ∧ BInv tEnd ∧ tu'.pc = tEnd.pc ∧
      PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
      threadSurvEvs (lst ++ tail) 0 =
        threadSurvEvs lst 0 ++ ((i, .touch 0 pend.cell
          (h.touch (x.uarchAt i pend.cell) pend.ins pend.touch)) :: evs).filterMap
          (fun p => threadSurvEv 0 p.2) ∧
      ∀ e ∈ tail, e = .crash →
        ∃ p ∈ (i, .touch 0 pend.cell
          (h.touch (x.uarchAt i pend.cell) pend.ins pend.touch)) :: evs, p.2 = .crash := by
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨pp, h0, -, htk0, -⟩ | ⟨pp, h0, -, -, hpcx⟩ |
      ⟨pp, h0, -, htk0, -⟩ | ⟨pp, h0, -, -, hpcx⟩
    · rw [h0] at hown
      cases hown
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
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
        hsub hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [touchEv])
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
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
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
        hsub hsuccInvX (fun p hp => hev p (List.mem_cons_of_mem _ hp)) _ (lst ++ [touchEv])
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

end Gabbro.Core.Goal
