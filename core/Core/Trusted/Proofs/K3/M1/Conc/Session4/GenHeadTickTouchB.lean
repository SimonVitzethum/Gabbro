module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenCoupleDefB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  The tick and touch forms of the next event of a coupled thread of the
  generalised session body over B (`thread_head_tick_sessGen`,
  `thread_head_touch_sessGen`, the tick and touch cases of
  `thread_head_form` in `F1/FamB3`): forced by the phase, the timing state
  before it, and the pinned view and touch of the strengthened invariant.
  A tick may also follow the silent step itself, hence the slack phases.
-/

/-- The tick form of the next event of a coupled thread. -/
theorem thread_head_tick_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z : Execution}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    {N : Nat} {t : TCtl} {eh : List (Nat × Ev)} {d : Nat} {rd : Bool}
    (hth : Thread z (M.code txt) hw 0 t eh) (ht : SessGenBInvD outFirst hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, .tick 0 d rd) ∈ eh) :
    (d = hw.dur (.ask 0) (z.uarchAt N (hw.timingCell 0)) ⟨1, fun _ => 0, 0, [0]⟩ ∧
      rd = false ∧ sessGenPhase t = 10 ∧ outFirst = false) ∨
    (d = hw.dur (.send 0 2 0 0 false none) (z.uarchAt N (hw.timingCell 0))
      ⟨1, fun _ => 0, 0, []⟩ ∧ rd = false ∧ sessGenPhase t = 10 ∧ outFirst = true) ∨
    (d = hw.dur (.take 1 0) (z.uarchAt N (hw.timingCell 0)) ⟨2, fun _ => 0, 0, [0]⟩ ∧
      rd = true ∧ (sessGenPhase t = 12 ∨ sessGenPhase t = 2)) ∨
    (d = hw.dur (.msgPayload 2 1) (z.uarchAt N (hw.timingCell 0)) ⟨3, fun _ => 0, 0, []⟩ ∧
      rd = false ∧ (sessGenPhase t = 14 ∨ sessGenPhase t = 3)) ∨
    (d = hw.dur (.send 0 2 0 0 false none) (z.uarchAt N (hw.timingCell 0))
      ⟨4, fun _ => 0, 0, []⟩ ∧ rd = false ∧ sessGenPhase t = 16) ∨
    (d = hw.dur (.jump 2) (z.uarchAt N (hw.timingCell 0)) ⟨5, fun _ => 0, 0, []⟩ ∧
      rd = false ∧ (sessGenPhase t = 18 ∨ sessGenPhase t = 5)) := by
  have hInstr6 : ∀ pc i, (M.code txt).instr pc = some i →
      (pc = 1 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 1 ∧ i = .ask 0) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2) :=
    fun pc i h => instrCases_sessGen_six F.instrCases h
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  have htreg : ∀ r, t.reg r = 0 := sessGenBInvD_reg_zero ht
  have hfreg : t.reg = fun _ => 0 := funext htreg
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ |
        ⟨hpc1, rins⟩) := hInstr6 t.pc ins hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | take m q j msg hev _ _ _ =>
            exact (hNoRecv j 0 msg hev).elim
        | takeNone m q _ =>
            have hph1 : sessGenPhase t = 2 := by simp only [sessGenPhase, hown, hpc1]
            have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
            have hpcj : (t.atJoin (M.code txt).joinAt).pc = 2 := hpc1
            have htpost : SessGenBInvD outFirst hw
                { sessPostTake (t.atJoin (M.code txt).joinAt) with
                  owed := some (⟨.take 1 0, (t.atJoin (M.code txt).joinAt).view (.take 1 0),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      (sessPostTake (t.atJoin (M.code txt).joinAt)) (.take 1 0),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
              sessGenBInvD_silent_take htj hpcj (hDom _ dm hdm)
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @tick t1 p1 i1 evs1 hown1 htk1 hu1 _ =>
                have hins1 : p1.ins = .take 1 0 :=
                  congrArg Pending.ins (Option.some.inj hown1.symm)
                have hw1 : p1.w = w := congrArg Pending.w (Option.some.inj hown1.symm)
                have hcell1 : p1.cell = hw.timingCell dm :=
                  congrArg Pending.cell (Option.some.inj hown1.symm)
                have hview1 : p1.view = (t.atJoin (M.code txt).joinAt).view (.take 1 0) :=
                  congrArg Pending.view (Option.some.inj hown1.symm)
                have hdm0 : dm = 0 := hDom _ dm hdm
                have htaddr : (t.atJoin (M.code txt).joinAt).touchAddr (.take 1 0) = 0 :=
                  touchAddr_sessGen (Or.inr (Or.inl rfl))
                have hcell : (t.atJoin (M.code txt).joinAt).cellBases (.take 1 0) = [0] :=
                  cellBases_sessGen_at (sessGenBInvD_reg_zero htj 0) (Or.inr rfl)
                have hfregj : (t.atJoin (M.code txt).joinAt).reg = fun _ => 0 :=
                  funext (sessGenBInvD_reg_zero htj)
                refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, Or.inr hph1⟩))
                · rw [hcell1, hdm0, hw1] at hu1
                  rw [hins1, hw1, hview1, ← hu1]
                  have hview : (t.atJoin (M.code txt).joinAt).view (.take 1 0) =
                      ⟨2, fun _ => 0, 0, [0]⟩ := by
                    simp only [TCtl.view, hpcj, hfregj, htaddr, hcell]
                  rw [hview]
                · simp only [hins1, Instr.readsArrival]
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpe := Option.some.inj hown1.symm
                rw [hpe] at htk1
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · subst rins
        cases hs with
        | msgPayload r m =>
            have hph1 : sessGenPhase t = 3 := by simp only [sessGenPhase, hown, hpc1]
            have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
            have hpcj : (t.atJoin (M.code txt).joinAt).pc = 3 := hpc1
            have htpost : SessGenBInvD outFirst hw
                { sessPostMsgPayload (t.atJoin (M.code txt).joinAt) with
                  owed := some (⟨.msgPayload 2 1,
                    (t.atJoin (M.code txt).joinAt).view (.msgPayload 2 1),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      (sessPostMsgPayload (t.atJoin (M.code txt).joinAt)) (.msgPayload 2 1),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
              sessGenBInvD_silent_msgPayload htj hpcj (hDom _ dm hdm)
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @tick t1 p1 i1 evs1 hown1 htk1 hu1 _ =>
                have hins1 : p1.ins = .msgPayload 2 1 :=
                  congrArg Pending.ins (Option.some.inj hown1.symm)
                have hw1 : p1.w = w := congrArg Pending.w (Option.some.inj hown1.symm)
                have hcell1 : p1.cell = hw.timingCell dm :=
                  congrArg Pending.cell (Option.some.inj hown1.symm)
                have hview1 : p1.view = (t.atJoin (M.code txt).joinAt).view (.msgPayload 2 1) :=
                  congrArg Pending.view (Option.some.inj hown1.symm)
                have hdm0 : dm = 0 := hDom _ dm hdm
                have htaddr : (t.atJoin (M.code txt).joinAt).touchAddr (.msgPayload 2 1) = 0 :=
                  touchAddr_sessGen (Or.inr (Or.inr (Or.inl rfl)))
                have hcell : (t.atJoin (M.code txt).joinAt).cellBases (.msgPayload 2 1) = [] :=
                  cellBases_sessGen_other (Or.inl rfl)
                have hfregj : (t.atJoin (M.code txt).joinAt).reg = fun _ => 0 :=
                  funext (sessGenBInvD_reg_zero htj)
                refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, Or.inr hph1⟩)))
                · rw [hcell1, hdm0, hw1] at hu1
                  rw [hins1, hw1, hview1, ← hu1]
                  have hview : (t.atJoin (M.code txt).joinAt).view (.msgPayload 2 1) =
                      ⟨3, fun _ => 0, 0, []⟩ := by
                    simp only [TCtl.view, hpcj, hfregj, htaddr, hcell]
                  rw [hview]
                · simp only [hins1, Instr.readsArrival]
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpe := Option.some.inj hown1.symm
                rw [hpe] at htk1
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have hph1 : sessGenPhase t = 5 := by simp only [sessGenPhase, hown, hpc1]
            have htj := sessGenBInvD_atJoin ht (M.code txt).joinAt
            have hpcj : (t.atJoin (M.code txt).joinAt).pc = 5 := hpc1
            have htpost : SessGenBInvD outFirst hw
                { { (t.atJoin (M.code txt).joinAt) with pc := 2 } with
                  owed := some (⟨.jump 2, (t.atJoin (M.code txt).joinAt).view (.jump 2),
                    (t.atJoin (M.code txt).joinAt).touchOf
                      { (t.atJoin (M.code txt).joinAt) with pc := 2 } (.jump 2),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
              sessGenBInvD_silent_jump htj hpcj (hDom _ dm hdm)
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @tick t1 p1 i1 evs1 hown1 htk1 hu1 _ =>
                have hins1 : p1.ins = .jump 2 :=
                  congrArg Pending.ins (Option.some.inj hown1.symm)
                have hw1 : p1.w = w := congrArg Pending.w (Option.some.inj hown1.symm)
                have hcell1 : p1.cell = hw.timingCell dm :=
                  congrArg Pending.cell (Option.some.inj hown1.symm)
                have hview1 : p1.view = (t.atJoin (M.code txt).joinAt).view (.jump 2) :=
                  congrArg Pending.view (Option.some.inj hown1.symm)
                have hdm0 : dm = 0 := hDom _ dm hdm
                have htaddr : (t.atJoin (M.code txt).joinAt).touchAddr (.jump 2) = 0 :=
                  touchAddr_sessGen (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                have hcell : (t.atJoin (M.code txt).joinAt).cellBases (.jump 2) = [] :=
                  cellBases_sessGen_other (Or.inr (Or.inr rfl))
                have hfregj : (t.atJoin (M.code txt).joinAt).reg = fun _ => 0 :=
                  funext (sessGenBInvD_reg_zero htj)
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, Or.inr hph1⟩)))))
                · rw [hcell1, hdm0, hw1] at hu1
                  rw [hins1, hw1, hview1, ← hu1]
                  have hview : (t.atJoin (M.code txt).joinAt).view (.jump 2) =
                      ⟨5, fun _ => 0, 0, []⟩ := by
                    simp only [TCtl.view, hpcj, hfregj, htaddr, hcell]
                  rw [hview]
                · simp only [hins1, Instr.readsArrival]
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpe := Option.some.inj hown1.symm
                rw [hpe] at htk1
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
  | @tick t p i evs hown htk hu _ =>
      have hpin := ht.2 p hown
      rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        by_cases ho : outFirst = true
        · subst ho
          simp only [↓reduceIte] at hins
          rcases (hpin.2.2.2.2.1 hins) with ⟨hv, -⟩ | ⟨hv, -⟩
          · exact Or.inr (Or.inl ⟨by rw [hins, ← hu, hpin.1, hv], by rw [hins], hph, rfl⟩)
          · have hpcv := congrArg View.pc hv
            simp only [TCtl.view, hpc] at hpcv
            exact absurd hpcv (by omega)
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have hins' : p.ins = .ask 0 := hins
          exact Or.inl ⟨by rw [hins', ← hu, hpin.1, (hpin.2.1 hins').1], by rw [hins'], hph, hf⟩
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        exact Or.inr (Or.inr (Or.inl ⟨by rw [hins, ← hu, hpin.1, (hpin.2.2.1 hins).1],
          by rw [hins], Or.inl hph⟩))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hins, ← hu, hpin.1, (hpin.2.2.2.1 hins).1],
          by rw [hins], Or.inl hph⟩)))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        rcases (hpin.2.2.2.2.1 hins) with ⟨hv, -⟩ | ⟨hv, -⟩
        · have hpcv := congrArg View.pc hv
          simp only [TCtl.view, hpc] at hpcv
          exact absurd hpcv (by omega)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by rw [hins, ← hu, hpin.1, hv], by rw [hins], hph⟩))))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by rw [hins, ← hu, hpin.1, (hpin.2.2.2.2.2 hins).1], by rw [hins], Or.inl hph⟩)))))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'

/-- The touch form of the next event of a coupled thread. -/
theorem thread_head_touch_sessGen {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {hw : Hw} (hc : hw.cpuFaults = false)
    {z : Execution}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0)
    (hNoRecv : ∀ j c m, z.event j ≠ some (.recv c m))
    {N : Nat} {t : TCtl} {eh : List (Nat × Ev)} {cell w : Nat}
    (hth : Thread z (M.code txt) hw 0 t eh) (ht : SessGenBInvD outFirst hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, .touch 0 cell w) ∈ eh) :
    (cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.ask 0)
        ⟨1, 2, 0, fun _ => 0, fun _ => 0, [0], 0⟩ ∧ sessGenPhase t = 11 ∧ outFirst = false) ∨
    (cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.take 1 0)
        ⟨2, 3, 0, fun _ => 0, fun _ => 0, [0], 0⟩ ∧ sessGenPhase t = 13) ∨
    (cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.msgPayload 2 1)
        ⟨3, 4, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ sessGenPhase t = 15) ∨
    (cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.send 0 2 0 0 false none)
        ⟨1, 2, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ sessGenPhase t = 11 ∧ outFirst = true) ∨
    (cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.send 0 2 0 0 false none)
        ⟨4, 5, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ sessGenPhase t = 17) ∨
    (cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.jump 2)
        ⟨5, 2, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ sessGenPhase t = 19) := by
  have hInstr6 : ∀ pc i, (M.code txt).instr pc = some i →
      (pc = 1 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 1 ∧ i = .ask 0) ∨
      (pc = 2 ∧ i = .take 1 0) ∨ (pc = 3 ∧ i = .msgPayload 2 1) ∨
      (pc = 4 ∧ i = .send 0 2 0 0 false none) ∨ (pc = 5 ∧ i = .jump 2) :=
    fun pc i h => instrCases_sessGen_six F.instrCases h
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ | ⟨hpc1, rins⟩ |
        ⟨hpc1, rins⟩) := hInstr6 t.pc ins hins
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | take m q j msg hev _ _ _ =>
            exact (hNoRecv j 0 msg hev).elim
        | takeNone m q _ =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpe := Option.some.inj hown1.symm
                rw [hpe] at htk1
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · subst rins
        cases hs with
        | msgPayload r m =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpe := Option.some.inj hown1.symm
                rw [hpe] at htk1
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpe := Option.some.inj hown1.symm
                rw [hpe] at htk1
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
  | @touch t p i evs hown htk _ =>
      have hpin := ht.2 p hown
      rcases sessGenBInvD_phase ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h
        rw [hown] at hn
        cases hn
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        by_cases ho : outFirst = true
        · subst ho
          simp only [↓reduceIte] at hins
          rcases (hpin.2.2.2.2.1 hins) with ⟨-, ht2⟩ | ⟨-, ht2⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpin.1,
              by rw [hins, hpin.1, ht2], hph, rfl⟩)))
          · have hpcv := congrArg Touch.pc ht2
            simp only [TCtl.touchOf, hpc] at hpcv
            exact absurd hpcv (by omega)
        · have hf : outFirst = false := by simp only [Bool.not_eq_true] at ho; exact ho
          subst hf
          have hins' : p.ins = .ask 0 := hins
          exact Or.inl ⟨hpin.1, by rw [hins', hpin.1, (hpin.2.1 hins').2], hph, hf⟩
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        exact Or.inr (Or.inl ⟨hpin.1, by rw [hins, hpin.1, (hpin.2.2.1 hins).2], hph⟩)
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        exact Or.inr (Or.inr (Or.inl ⟨hpin.1, by rw [hins, hpin.1, (hpin.2.2.2.1 hins).2], hph⟩))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        rcases (hpin.2.2.2.2.1 hins) with ⟨-, ht2⟩ | ⟨-, ht2⟩
        · have hpcv := congrArg Touch.pc ht2
          simp only [TCtl.touchOf, hpc] at hpcv
          exact absurd hpcv (by omega)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpin.1,
            by rw [hins, hpin.1, ht2], hph⟩))))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'
      · obtain ⟨p0, h0b, hins, -, hpc, hph⟩ := h
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpin.1,
          by rw [hins, hpin.1, (hpin.2.2.2.2.2 hins).2], hph⟩)))))
      · obtain ⟨p', h0', -, htk', -, -⟩ := h
        have hpp : p' = p := Option.some.inj (h0'.symm.trans hown)
        rw [hpp, htk] at htk'
        cases htk'

end Gabbro.Core.Goal.M1.Session4
