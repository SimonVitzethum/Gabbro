module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableFormsB
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  Step lemmas for the portability replay simulation over machine B at a family program,
  extracted from the simulation induction: each takes the induction hypothesis for the
  continuation derivation as a hypothesis and performs one thread step. This is
  `B/PortableBSteps.lean` with the code, domain map, head address, send label, channel and
  answer labels as parameters.
-/

/-- The tick step of the portability simulation. -/
theorem f1_simTickStep {C : Code} {dom : Ctx → Nat} {head lbl ch : Nat} {qlab : Nat → Nat}
    {x : Execution} {h h' : Hw} (hc : h.cpuFaults = false)
    (hrecv : ∀ m : Message, (∃ i, x.event i = some (.recv 0 m)) →
      m.label = qlab m.qid ∧ m.payload < 2 ^ 64)
    {t : TCtl} {pend : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (hown : t.owed = some pend) (htk : pend.ticked = false)
    (hsub : f1BInv head lbl ch { t with owed := some { pend with ticked := true } } →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      ∀ (tu : TCtl) (lst : List Ev), f1BInv head lbl ch tu →
        tu.pc = ({ t with owed := some { pend with ticked := true } } : TCtl).pc →
        (∀ e ∈ lst, f1YEvForm lbl ch qlab e) →
        PendCorr (h'.timingCell 0) { t with owed := some { pend with ticked := true } } tu lst →
        ∃ (tail : List Ev) (tu' tEnd : TCtl),
          Thread (Execution.ofList (lst ++ tail) dom none) C h' 0 tu
            (idxList lst.length tail) ∧
          (∀ e ∈ tail, f1YEvForm lbl ch qlab e) ∧ f1BInv head lbl ch tu' ∧
          f1BInv head lbl ch tEnd ∧ tu'.pc = tEnd.pc ∧
          PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
          threadSurvEvs (lst ++ tail) 0 =
            threadSurvEvs lst 0 ++ evs.filterMap (fun p => threadSurvEv 0 p.2) ∧
          ∀ e ∈ tail, e = .crash → ∃ p ∈ evs, p.2 = .crash)
    (ht : f1BInv head lbl ch t)
    (hev : ∀ p ∈ (i, .tick 0 (h.dur pend.ins pend.w pend.view) pend.ins.readsArrival) :: evs,
      x.event p.1 = some p.2)
    (tu : TCtl) (lst : List Ev) (huTu : f1BInv head lbl ch tu) (hpc : tu.pc = t.pc)
    (hlst : ∀ e ∈ lst, f1YEvForm lbl ch qlab e)
    (hpend : PendCorr (h'.timingCell 0) t tu lst) :
    ∃ (tail : List Ev) (tu' tEnd : TCtl),
      Thread (Execution.ofList (lst ++ tail) dom none) C h' 0 tu
        (idxList lst.length tail) ∧
      (∀ e ∈ tail, f1YEvForm lbl ch qlab e) ∧ f1BInv head lbl ch tu' ∧
      f1BInv head lbl ch tEnd ∧ tu'.pc = tEnd.pc ∧
      PendCorr (h'.timingCell 0) tEnd tu' (lst ++ tail) ∧
      threadSurvEvs (lst ++ tail) 0 =
        threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pend.ins pend.w pend.view)
          pend.ins.readsArrival) :: evs).filterMap
          (fun p => threadSurvEv 0 p.2) ∧
      ∀ e ∈ tail, e = .crash →
        ∃ p ∈ (i, .tick 0 (h.dur pend.ins pend.w pend.view) pend.ins.readsArrival) :: evs,
          p.2 = .crash := by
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
    have hsuccInvX : f1BInv head lbl ch { t with owed := some { pp with ticked := true } } :=
      ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpcx⟩))⟩
    have hsuccInv : f1BInv head lbl ch { tu with owed := some { p' with ticked := true } } :=
      ⟨huTu.1, huTu.2.1, huTu.2.2.1, huTu.2.2.2.1, huTu.2.2.2.2.1, huTu.2.2.2.2.2.1,
        huTu.2.2.2.2.2.2.1, huTu.2.2.2.2.2.2.2.1,
        Or.inr (Or.inr (Or.inl ⟨_, rfl, by rw [← hinsEq]; exact hins, rfl,
          by rw [hpc, hpcx]⟩))⟩
    have hpend' : PendCorr (h'.timingCell 0) { t with owed := some { pp with ticked := true } }
        { tu with owed := some { p' with ticked := true } } (lst ++ [tickEv]) :=
      Or.inr ⟨_, _, rfl, rfl, hinsEq, rfl,
        hwEq.trans (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
          (e := tickEv) rfl).symm, hcellEq⟩
    have hlst' : ∀ e ∈ lst ++ [tickEv], f1YEvForm lbl ch qlab e := by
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
        threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pp.ins pp.w pp.view)
          pp.ins.readsArrival) :: evs).filterMap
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
      have hhead : threadSurvEv 0 (.tick 0 (h.dur pp.ins pp.w pp.view)
          pp.ins.readsArrival) = some (.tick 0 0 pp.ins.readsArrival) := by
        simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
          ite_false, Bool.true_eq_false, and_true, true_and]
      rw [hsurv', happend, List.filterMap_cons, hhead]
      simp only [Option.toList_some, List.append_assoc, ← hinsEq] <;> rfl
    have hcrashCorr : ∀ e ∈ tickEv :: tail', e = .crash →
        ∃ p ∈ (i, .tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) :: evs,
          p.2 = .crash := by
      intro e he hcrash
      cases he with
      | head =>
        rw [htickEvDef] at hcrash
        cases hcrash
      | tail _ he =>
        obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
        exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
    refine ⟨tickEv :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
    · have hforms : ∀ e ∈ lst ++ tickEv :: tail', f1YEvForm lbl ch qlab e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hlst e he
        · cases he with
          | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
          | tail _ he => exact hforms' e he
      have htkTu : p'.ticked = false := htkEq.symm.trans htk
      have huarch : (Execution.ofList (lst ++ tickEv :: tail') dom none).uarchAt
          lst.length p'.cell = p'.w := by
        rw [hcellEq]
        show (Execution.ofList (lst ++ tickEv :: tail') dom none).uarchAt
          lst.length (h'.timingCell 0) = p'.w
        rw [f1_uarchAt_append_take, ← hwEq]
      rw [htickEvDef]
      exact @Thread.tick (Execution.ofList (lst ++ tickEv :: tail') dom none)
        C h' 0 tu p' lst.length (idxList (lst.length + 1) tail') hoTu htkTu huarch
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
    have hsuccInvX : f1BInv head lbl ch { t with owed := some { pp with ticked := true } } :=
      ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpcx⟩)))⟩
    have hsuccInv : f1BInv head lbl ch { tu with owed := some { p' with ticked := true } } :=
      ⟨huTu.1, huTu.2.1, huTu.2.2.1, huTu.2.2.2.1, huTu.2.2.2.2.1, huTu.2.2.2.2.2.1,
        huTu.2.2.2.2.2.2.1, huTu.2.2.2.2.2.2.2.1,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, by rw [← hinsEq]; exact hins, rfl,
          by rw [hpc, hpcx]⟩)))⟩
    have hpend' : PendCorr (h'.timingCell 0) { t with owed := some { pp with ticked := true } }
        { tu with owed := some { p' with ticked := true } } (lst ++ [tickEv]) :=
      Or.inr ⟨_, _, rfl, rfl, hinsEq, rfl,
        hwEq.trans (cellFold_append_single_none (cell := h'.timingCell 0) (l := lst)
          (e := tickEv) rfl).symm, hcellEq⟩
    have hlst' : ∀ e ∈ lst ++ [tickEv], f1YEvForm lbl ch qlab e := by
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
        threadSurvEvs lst 0 ++ ((i, .tick 0 (h.dur pp.ins pp.w pp.view)
          pp.ins.readsArrival) :: evs).filterMap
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
      have hhead : threadSurvEv 0 (.tick 0 (h.dur pp.ins pp.w pp.view)
          pp.ins.readsArrival) = some (.tick 0 0 pp.ins.readsArrival) := by
        simp only [threadSurvEv, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true,
          ite_false, Bool.true_eq_false, and_true, true_and]
      rw [hsurv', happend, List.filterMap_cons, hhead]
      simp only [Option.toList_some, List.append_assoc, ← hinsEq] <;> rfl
    have hcrashCorr : ∀ e ∈ tickEv :: tail', e = .crash →
        ∃ p ∈ (i, .tick 0 (h.dur pp.ins pp.w pp.view) pp.ins.readsArrival) :: evs,
          p.2 = .crash := by
      intro e he hcrash
      cases he with
      | head =>
        rw [htickEvDef] at hcrash
        cases hcrash
      | tail _ he =>
        obtain ⟨p, hp, hp2⟩ := hcrash' e he hcrash
        exact ⟨p, List.mem_cons_of_mem _ hp, hp2⟩
    refine ⟨tickEv :: tail', tu'', tEnd, ?_, ?_, hu'', htEnd, hpcEnd, hpendEnd, hsurv, hcrashCorr⟩
    · have hforms : ∀ e ∈ lst ++ tickEv :: tail', f1YEvForm lbl ch qlab e := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hlst e he
        · cases he with
          | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
          | tail _ he => exact hforms' e he
      have htkTu : p'.ticked = false := htkEq.symm.trans htk
      have huarch : (Execution.ofList (lst ++ tickEv :: tail') dom none).uarchAt
          lst.length p'.cell = p'.w := by
        rw [hcellEq]
        show (Execution.ofList (lst ++ tickEv :: tail') dom none).uarchAt
          lst.length (h'.timingCell 0) = p'.w
        rw [f1_uarchAt_append_take, ← hwEq]
      rw [htickEvDef]
      exact @Thread.tick (Execution.ofList (lst ++ tickEv :: tail') dom none)
        C h' 0 tu p' lst.length (idxList (lst.length + 1) tail') hoTu htkTu huarch
        hth'
    · intro e he
      cases he with
      | head => exact Or.inr (Or.inl ⟨h'.dur p'.ins p'.w p'.view, p'.ins.readsArrival, rfl⟩)
      | tail _ he => exact hforms' e he
  · have hpp : pp = pend := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk

end Gabbro.Core.Goal.M1.FamB4
