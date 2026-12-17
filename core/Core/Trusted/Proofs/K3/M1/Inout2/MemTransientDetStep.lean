module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemRunsB
public import Core.Trusted.Proofs.K3.M1.Inout2.MemTransientDetSmall

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The step case of transient determinacy for `p_mem` (assignment K3-W2b, extracted
  from `MemProbSecureA.lean` so each declaration elaborates within its heartbeat
  budget): a generic transient step is determined by its script, up to the label
  of register `3`.
-/

/-- Step case of transient determinacy for `p_mem`. -/
theorem transient_det_mem_step {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx}
    {tl done : List (Ctx × Nat)} {fw : List (Loc × Nat)}
    {l l' : Ctl} {w w' ds : Nat} {i : Instr} {r : Option Step}
    {nt : Nat} {sc0 : List TChoice}
    (hinstr : (M.code txt).instr l.pc = some i)
    (htrans : i.transient hw.specBarrier hw.specFollowsCode = true)
    (hpass : i.passable = false)
    (hnotclock : ∀ cr, i ≠ .clock cr)
    (hexec : Exec hw s c l (hw.dur i w (ctlView l i)) tl i r l')
    (htail : Transient (M.code txt) hw s c tl (done ++ [(c, hw.dur i w (ctlView l i))])
      (Step.stores r ++ fw) nt l' (hw.touch w i (touchOf l l' i)) w' ds sc0)
    (ih : ∀ {done2 n2 l2 w2' ds2},
      Transient (M.code txt) hw s c tl done2 (Step.stores r ++ fw) n2 l2
          (hw.touch w i (touchOf l l' i)) w2' ds2 sc0 →
      l'.pc = l2.pc → (∀ r, l'.reg r = l2.reg r) → (∀ r, l'.cap r = l2.cap r) →
      l'.ctl = l2.ctl → (∀ r, r ≠ 3 → l'.lab r = l2.lab r) →
      nt = n2 ∧ w' = w2' ∧ ds = ds2)
    {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat}
    (h2 : Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 (.step :: sc0))
    (hpc : l.pc = l2.pc) (hreg : ∀ r, l.reg r = l2.reg r) (hcap : ∀ r, l.cap r = l2.cap r)
    (hctl : l.ctl = l2.ctl) (hlab : ∀ r, r ≠ 3 → l.lab r = l2.lab r) :
    nt + 1 = n2 ∧ w' = w2' ∧ hw.dur i w (ctlView l i) + ds = ds2 := by
    cases h2 with
    | step hinstr2 htrans2 hpass2 _ hexec2 htail2 =>
        rcases F.instrCases _ _ hinstr with ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ |
          ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ |
          ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc1, rfl⟩ <;>
        rcases F.instrCases _ _ hinstr2 with ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ |
          ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ |
          ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ | ⟨hpc2, rfl⟩ <;> try (exfalso; omega)
        · cases hexec <;> cases hexec2
          have hpc' : ((l.set 0 512 l.ctlLab).next).pc =
              ((l2.set 0 512 l2.ctlLab).next).pc := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, ((l.set 0 512 l.ctlLab).next).reg r =
              ((l2.set 0 512 l2.ctlLab).next).reg r := fun r => by
            by_cases hr : r = 0
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → ((l.set 0 512 l.ctlLab).next).lab r =
              ((l2.set 0 512 l2.ctlLab).next).lab r := fun r hr => by
            by_cases hr0 : r = 0
            · subst hr0
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              simp only [Ctl.ctlLab, hctl]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr0]
              exact hlab r hr
          have htouch : hw.touch w (.const 0 512)
              (touchOf l ((l.set 0 512 l.ctlLab).next) (.const 0 512)) =
              hw.touch w (.const 0 512)
              (touchOf l2 ((l2.set 0 512 l2.ctlLab).next) (.const 0 512)) :=
            congrArg (hw.touch w (.const 0 512)) (by
              have htaddr : touchAddr l (.const 0 512) = touchAddr l2 (.const 0 512) := rfl
              have hbases : cellBases l (.const 0 512) = cellBases l2 (.const 0 512) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.const 0 512) = ctlView l2 (.const 0 512) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · exact (Bool.false_ne_true htrans).elim
        · have h8eq : l.reg 8 = l2.reg 8 := hreg 8
          cases hexec with
          | branchTaken _ _ hne1 =>
              cases hexec2 with
              | branchTaken _ _ hne2 =>
                  have hpc' : (l.branched 8 (base + 4)).pc =
                      (l2.branched 8 (base + 4)).pc := rfl
                  have hctl' : (l.branched 8 (base + 4)).ctl =
                      (l2.branched 8 (base + 4)).ctl := by
                    show ((l.lab 8 ||| (((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0),
                        l.pc) :: l.ctl.filter (fun e => e.2 != l.pc)) =
                      ((l2.lab 8 ||| (((l2.ctl.find? fun e => e.2 == l2.pc).map Prod.fst).getD 0),
                        l2.pc) :: l2.ctl.filter (fun e => e.2 != l2.pc))
                    rw [hlab 8 (by decide), hctl, hpc]
                  have htouch : hw.touch w (.branch 8 (base + 4))
                      (touchOf l (l.branched 8 (base + 4)) (.branch 8 (base + 4))) =
                      hw.touch w (.branch 8 (base + 4))
                      (touchOf l2 (l2.branched 8 (base + 4)) (.branch 8 (base + 4))) :=
                    congrArg (hw.touch w (.branch 8 (base + 4))) (by
                      have htaddr : touchAddr l (.branch 8 (base + 4)) =
                          touchAddr l2 (.branch 8 (base + 4)) := by
                        simp only [touchAddr]
                        exact hpc
                      have hbases : cellBases l (.branch 8 (base + 4)) =
                          cellBases l2 (.branch 8 (base + 4)) := rfl
                      exact (Touch.mk.injEq).mpr ⟨hpc, rfl, htaddr, funext hreg, funext hreg,
                        hbases, rfl⟩)
                  rw [← htouch] at htail2
                  obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg hcap hctl' hlab
                  exact ⟨by rw [hn], hw2, by
                    have hview : ctlView l (.branch 8 (base + 4)) =
                        ctlView l2 (.branch 8 (base + 4)) := by
                      simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                        show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
                    rw [hview, hd]⟩
              | branchNext _ _ heq2 => exact (hne1 (h8eq.trans heq2)).elim
          | branchNext _ _ heq1 =>
              cases hexec2 with
              | branchTaken _ _ hne2 => exact (hne2 (h8eq.symm.trans heq1)).elim
              | branchNext _ _ heq2 =>
                  have hpc' : (l.branched 8 (l.pc + 1)).pc =
                      (l2.branched 8 (l2.pc + 1)).pc := congrArg (· + 1) hpc
                  have hctl' : (l.branched 8 (l.pc + 1)).ctl =
                      (l2.branched 8 (l2.pc + 1)).ctl := by
                    show ((l.lab 8 ||| (((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0),
                        l.pc) :: l.ctl.filter (fun e => e.2 != l.pc)) =
                      ((l2.lab 8 ||| (((l2.ctl.find? fun e => e.2 == l2.pc).map Prod.fst).getD 0),
                        l2.pc) :: l2.ctl.filter (fun e => e.2 != l2.pc))
                    rw [hlab 8 (by decide), hctl, hpc]
                  have htouch : hw.touch w (.branch 8 (base + 4))
                      (touchOf l (l.branched 8 (l.pc + 1)) (.branch 8 (base + 4))) =
                      hw.touch w (.branch 8 (base + 4))
                      (touchOf l2 (l2.branched 8 (l2.pc + 1)) (.branch 8 (base + 4))) :=
                    congrArg (hw.touch w (.branch 8 (base + 4))) (by
                      have htaddr : touchAddr l (.branch 8 (base + 4)) =
                          touchAddr l2 (.branch 8 (base + 4)) := by
                        simp only [touchAddr]
                        exact hpc
                      have hbases : cellBases l (.branch 8 (base + 4)) =
                          cellBases l2 (.branch 8 (base + 4)) := rfl
                      exact (Touch.mk.injEq).mpr ⟨hpc, rfl, htaddr, funext hreg, funext hreg,
                        hbases, rfl⟩)
                  rw [← htouch] at htail2
                  obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg hcap hctl' hlab
                  exact ⟨by rw [hn], hw2, by
                    have hview : ctlView l (.branch 8 (base + 4)) =
                        ctlView l2 (.branch 8 (base + 4)) := by
                      simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                        show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
                    rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have htouch : hw.touch w (.jump (base + 9))
              (touchOf l { l with pc := base + 9 } (.jump (base + 9))) =
              hw.touch w (.jump (base + 9))
              (touchOf l2 { l2 with pc := base + 9 } (.jump (base + 9))) :=
            congrArg (hw.touch w (.jump (base + 9))) (by
              have htaddr : touchAddr l (.jump (base + 9)) =
                  touchAddr l2 (.jump (base + 9)) := rfl
              have hbases : cellBases l (.jump (base + 9)) =
                  cellBases l2 (.jump (base + 9)) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, trivial, htaddr, funext hreg, funext hreg, hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 rfl hreg hcap hctl hlab
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.jump (base + 9)) =
                ctlView l2 (.jump (base + 9)) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have hpc' : ((l.set 2 7 l.ctlLab).next).pc =
              ((l2.set 2 7 l2.ctlLab).next).pc := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, ((l.set 2 7 l.ctlLab).next).reg r =
              ((l2.set 2 7 l2.ctlLab).next).reg r := fun r => by
            by_cases hr : r = 2
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → ((l.set 2 7 l.ctlLab).next).lab r =
              ((l2.set 2 7 l2.ctlLab).next).lab r := fun r hr => by
            by_cases hr2 : r = 2
            · subst hr2
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              simp only [Ctl.ctlLab, hctl]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr2]
              exact hlab r hr
          have htouch : hw.touch w (.const 2 7)
              (touchOf l ((l.set 2 7 l.ctlLab).next) (.const 2 7)) =
              hw.touch w (.const 2 7)
              (touchOf l2 ((l2.set 2 7 l2.ctlLab).next) (.const 2 7)) :=
            congrArg (hw.touch w (.const 2 7)) (by
              have htaddr : touchAddr l (.const 2 7) = touchAddr l2 (.const 2 7) := rfl
              have hbases : cellBases l (.const 2 7) = cellBases l2 (.const 2 7) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.const 2 7) = ctlView l2 (.const 2 7) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have hpc' : ((l.set 4 0 l.ctlLab).next).pc =
              ((l2.set 4 0 l2.ctlLab).next).pc := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, ((l.set 4 0 l.ctlLab).next).reg r =
              ((l2.set 4 0 l2.ctlLab).next).reg r := fun r => by
            by_cases hr : r = 4
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → ((l.set 4 0 l.ctlLab).next).lab r =
              ((l2.set 4 0 l2.ctlLab).next).lab r := fun r hr => by
            by_cases hr4 : r = 4
            · subst hr4
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              simp only [Ctl.ctlLab, hctl]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr4]
              exact hlab r hr
          have htouch : hw.touch w (.const 4 0)
              (touchOf l ((l.set 4 0 l.ctlLab).next) (.const 4 0)) =
              hw.touch w (.const 4 0)
              (touchOf l2 ((l2.set 4 0 l2.ctlLab).next) (.const 4 0)) :=
            congrArg (hw.touch w (.const 4 0)) (by
              have htaddr : touchAddr l (.const 4 0) = touchAddr l2 (.const 4 0) := rfl
              have hbases : cellBases l (.const 4 0) = cellBases l2 (.const 4 0) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.const 4 0) = ctlView l2 (.const 4 0) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have hpc' : (l.next).pc = (l2.next).pc := by
            simp only [Ctl.next]
            rw [hpc]
          have haddr : l.addr 1 4 = l2.addr 1 4 := by
            simp only [Ctl.addr, hcap 1, hreg 4]
          have htouch : hw.touch w (.store 1 4 2 .sc 0 1 none)
              (touchOf l l.next (.store 1 4 2 .sc 0 1 none)) =
              hw.touch w (.store 1 4 2 .sc 0 1 none)
              (touchOf l2 l2.next (.store 1 4 2 .sc 0 1 none)) :=
            congrArg (hw.touch w (.store 1 4 2 .sc 0 1 none)) (by
              have htaddr : touchAddr l (.store 1 4 2 .sc 0 1 none) = touchAddr l2 (.store 1 4 2 .sc 0 1 none) := haddr
              have hbases : cellBases l (.store 1 4 2 .sc 0 1 none) = cellBases l2 (.store 1 4 2 .sc 0 1 none) 
                := by simp only [cellBases, hcap]
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg, hbases, rfl⟩)
          rw [← htouch] at htail2
          simp only [Step.stores, AccessKind.writes] at htail2
          rw [← haddr, ← hreg 2] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg hcap hctl hlab
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.store 1 4 2 .sc 0 1 none) =
                ctlView l2 (.store 1 4 2 .sc 0 1 none) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have haddr : l.addr 1 4 = l2.addr 1 4 := by
            simp only [Ctl.addr, hcap 1, hreg 4]
          have hpc' : (((l.set 3 (s.word (l.addr 1 4))
              (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                (joinLabel (l.capLab 1) l.ctlLab))).next).pc =
              (((l2.set 3 (s.word (l2.addr 1 4))
              (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                (joinLabel (l2.capLab 1) l2.ctlLab))).next).pc) ) := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, (((l.set 3 (s.word (l.addr 1 4))
              (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                (joinLabel (l.capLab 1) l.ctlLab))).next).reg r =
              (((l2.set 3 (s.word (l2.addr 1 4))
              (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                (joinLabel (l2.capLab 1) l2.ctlLab))).next).reg r )) := fun r => by
            by_cases hr : r = 3
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              rw [haddr]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → (((l.set 3 (s.word (l.addr 1 4))
              (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                (joinLabel (l.capLab 1) l.ctlLab))).next).lab r =
              (((l2.set 3 (s.word (l2.addr 1 4))
              (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                (joinLabel (l2.capLab 1) l2.ctlLab))).next).lab r )) := fun r hr => by
            simp only [Ctl.set, Ctl.next, upd, if_neg hr]
            exact hlab r hr
          have haddr : l.addr 1 4 = l2.addr 1 4 := by
            simp only [Ctl.addr, hcap 1, hreg 4]
          have htouch : hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l ((l.set 3 (s.word (l.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l.cap 1)) (l.lab 4))
                  (joinLabel (l.capLab 1) l.ctlLab))).next) (.load 3 1 4 .sc 0 1)) =
              hw.touch w (.load 3 1 4 .sc 0 1)
              (touchOf l2 ((l2.set 3 (s.word (l2.addr 1 4))
                (joinLabel (joinLabel (cellLabel s (l2.cap 1)) (l2.lab 4))
                  (joinLabel (l2.capLab 1) l2.ctlLab))).next) (.load 3 1 4 .sc 0 1)) :=
            congrArg (hw.touch w (.load 3 1 4 .sc 0 1)) (by
              have htaddr : touchAddr l (.load 3 1 4 .sc 0 1) = touchAddr l2 (.load 3 1 4 .sc 0 1) := haddr
              have hbases : cellBases l (.load 3 1 4 .sc 0 1) = cellBases l2 (.load 3 1 4 .sc 0 1) 
                := by simp only [cellBases, hcap]
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.load 3 1 4 .sc 0 1) =
                ctlView l2 (.load 3 1 4 .sc 0 1) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap, haddr]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have hpc' : (((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
              (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next).pc =
              (((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
              (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next).pc) ) := by
            simp only [Ctl.next, Ctl.set]
            rw [hpc]
          have hreg' : ∀ r, (((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
              (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next).reg r =
              (((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
              (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next).reg r)) :=
            fun r => by
            by_cases hr : r = 3
            · subst hr
              simp only [Ctl.set, Ctl.next, upd, ↓reduceIte]
              rw [hreg 3, hreg 2]
            · simp only [Ctl.set, Ctl.next, upd, if_neg hr]
              exact hreg r
          have hlab' : ∀ r, r ≠ 3 → (((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
              (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next).lab r =
              (((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
              (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next).lab r)) :=
            fun r hr => by
            simp only [Ctl.set, Ctl.next, upd, if_neg hr]
            exact hlab r hr
          have htouch : hw.touch w (.arith .add 3 3 2)
              (touchOf l ((l.set 3 (ArithOp.eval .add (l.reg 3) (l.reg 2))
                (joinLabel (joinLabel (l.lab 3) (l.lab 2)) l.ctlLab)).next)
                (.arith .add 3 3 2)) =
              hw.touch w (.arith .add 3 3 2)
              (touchOf l2 ((l2.set 3 (ArithOp.eval .add (l2.reg 3) (l2.reg 2))
                (joinLabel (joinLabel (l2.lab 3) (l2.lab 2)) l2.ctlLab)).next)
                (.arith .add 3 3 2)) :=
            congrArg (hw.touch w (.arith .add 3 3 2)) (by
              have htaddr : touchAddr l (.arith .add 3 3 2) = touchAddr l2 (.arith .add 3 3 2) := rfl
              have hbases : cellBases l (.arith .add 3 3 2) = cellBases l2 (.arith .add 3 3 2) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg', hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg' (fun r => hcap r) hctl hlab'
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.arith .add 3 3 2) =
                ctlView l2 (.arith .add 3 3 2) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have hpc' : (l.next).pc = (l2.next).pc := by
            simp only [Ctl.next]
            rw [hpc]
          have htouch : hw.touch w (.send 0 0 0 0 false none)
              (touchOf l l.next (.send 0 0 0 0 false none)) =
              hw.touch w (.send 0 0 0 0 false none)
              (touchOf l2 l2.next (.send 0 0 0 0 false none)) :=
            congrArg (hw.touch w (.send 0 0 0 0 false none)) (by
              have htaddr : touchAddr l (.send 0 0 0 0 false none) = touchAddr l2 (.send 0 0 0 0 false none) := rfl
              have hbases : cellBases l (.send 0 0 0 0 false none) = cellBases l2 (.send 0 0 0 0 false none) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, hpc', htaddr, funext hreg, funext hreg, hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 hpc' hreg hcap hctl hlab
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.send 0 0 0 0 false none) =
                ctlView l2 (.send 0 0 0 0 false none) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
        · cases hexec <;> cases hexec2
          have htouch : hw.touch w (.jump (base + 9))
              (touchOf l { l with pc := base + 9 } (.jump (base + 9))) =
              hw.touch w (.jump (base + 9))
              (touchOf l2 { l2 with pc := base + 9 } (.jump (base + 9))) :=
            congrArg (hw.touch w (.jump (base + 9))) (by
              have htaddr : touchAddr l (.jump (base + 9)) =
                  touchAddr l2 (.jump (base + 9)) := rfl
              have hbases : cellBases l (.jump (base + 9)) =
                  cellBases l2 (.jump (base + 9)) := rfl
              simp only [touchOf, Touch.mk.injEq]
              exact ⟨hpc, trivial, htaddr, funext hreg, funext hreg, hbases, rfl⟩)
          rw [← htouch] at htail2
          obtain ⟨hn, hw2, hd⟩ := ih htail2 rfl hreg hcap hctl hlab
          exact ⟨by rw [hn], hw2, by
            have hview : ctlView l (.jump (base + 9)) =
                ctlView l2 (.jump (base + 9)) := by
              simp only [ctlView, touchAddr, cellBases, Ctl.addr, hpc, hreg, hcap,
                show l.reg = l2.reg from funext hreg, show l.cap = l2.cap from funext hcap]
            rw [hview, hd]⟩
    | clock hinstr2 _ _ _ _ =>
        rw [← hpc] at hinstr2
        exact (hnotclock _ (Option.some.inj (hinstr.symm.trans hinstr2))).elim
    | squash hnotfits2 =>
        exact (hnotfits2 ⟨i, by rw [← hpc]; exact hinstr, htrans, hpass⟩).elim
/-- A transient run of `p_mem` is determined by its script, up to the label of
    register `3`: the only instructions it can meet are the nine body forms, whose
    executions are unique given the control off that label (an allocation runs by
    its own rule, at the base its script names), a choice that does not fit ends
    it, and every other choice is given by its head. -/
theorem transient_det_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {hw : Hw} {s : State} {c : Ctx} {tl : List (Ctx × Nat)} :
    ∀ {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice},
      Transient (M.code txt) hw s c tl done fw n l w w' ds sc →
      ∀ {done2 : List (Ctx × Nat)} {n2 : Nat} {l2 : Ctl} {w2' ds2 : Nat},
      Transient (M.code txt) hw s c tl done2 fw n2 l2 w w2' ds2 sc →
      l.pc = l2.pc → (∀ r, l.reg r = l2.reg r) → (∀ r, l.cap r = l2.cap r) →
      l.ctl = l2.ctl → (∀ r, r ≠ 3 → l.lab r = l2.lab r) →
      n = n2 ∧ w' = w2' ∧ ds = ds2 := by
  intro done fw n l0 w w' ds sc h1
  induction h1 with
  | stop =>
      intro done2 n2 l2 w2' ds2 h2 _ _ _ _ _
      cases h2
      exact ⟨rfl, rfl, rfl⟩
  | step hinstr htrans hpass hnotclock hexec htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_step F hinstr htrans hpass hnotclock hexec htail ih h2 hpc hreg hcap hctl hlab
  | clock hinstr _ _ _ _ =>
      intro done2 n2 l2 w2' ds2 _ _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | stale idx hinstr hcond hbypass htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_stale F hinstr hcond hbypass htail ih h2 hpc hreg hcap hctl hlab
  | redirect pc' hcond htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | redirect _ _ htail2 =>
          exact ih htail2 rfl hreg hcap hctl hlab
      | squash hnotfits2 =>
          exact (hnotfits2 (fun hsf => by
            have h := hcond hsf
            rwa [hpc] at h)).elim
  | forward idx hinstr hfw hcond htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_forward F hinstr hfw hcond htail ih h2 hpc hreg hcap hctl hlab
  | pass hinstr hpass htail ih =>
      intro done2 n2 l2 w2' ds2 _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
      · subst hi
        exact (Bool.false_ne_true hpass).elim
  | alloc base1 hinstr htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_alloc F hinstr htail ih h2 hpc hreg hcap hctl hlab
  | allocS base1 hinstr htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_allocS F hinstr htail ih h2 hpc hreg hcap hctl hlab
  | allocP base1 hinstr htail ih =>
      intro done2 n2 l2 w2' ds2 _ _ _ _ _
      obtain (⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ |
        ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩) := F.instrCases _ _ hinstr <;>
        simp only [reduceCtorEq] at hi
  | squash hnotfits =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      cases h2 with
      | squash => exact ⟨rfl, rfl, rfl⟩
      | step hinstr2 htrans2 hpass2 _ _ _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | clock hinstr2 htrans2 hpass2 _ _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨_, hinstr2, htrans2, hpass2⟩).elim
      | stale idx2 hinstr2 hcond2 hbypass2 _ =>
          rw [← hpc] at hinstr2
          refine (hnotfits ⟨_, _, _, _, _, _, _, _, _, _, hinstr2, hbypass2, ?_⟩).elim
          rcases hcond2 with ⟨hc', ha', hb', hf'⟩ | hb'
          · refine Or.inl ⟨hc', ?_, hb', hf'⟩
            rw [ha']
            simp only [Ctl.addr, ← hcap, ← hreg]
          · exact Or.inr hb'
      | redirect pc2 hcond2 _ =>
          exact (hnotfits (fun hsf => by
            have h := hcond2 hsf
            rwa [← hpc] at h)).elim
      | forward idx2 hinstr2 hfw2 hcond2 _ =>
          rw [← hpc] at hinstr2
          refine (hnotfits ⟨_, _, _, _, _, _, _, _, hinstr2, hfw2, ?_⟩).elim
          rcases hcond2 with ha2 | hb2
          · refine Or.inl ?_
            rw [ha2]
            simp only [Ctl.addr, ← hcap, ← hreg]
          · exact Or.inr hb2
      | pass hinstr2 hpass2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨_, hinstr2, hpass2⟩).elim
      | alloc base2 hinstr2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits (Or.inl ⟨_, _, _, _, _, _, _, hinstr2⟩)).elim
      | allocS base2 hinstr2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hinstr2⟩))).elim
      | allocP base2 hinstr2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits (Or.inr (Or.inr ⟨_, _, _, _, _, hinstr2⟩))).elim
      | current a2 hinstr2 hcond2 _ =>
          rw [← hpc] at hinstr2
          exact (hnotfits ⟨⟨_, _, _, _, _, _, hinstr2⟩, hcond2⟩).elim
  | current a hinstr hcond htail ih =>
      intro done2 n2 l2 w2' ds2 h2 hpc hreg hcap hctl hlab
      exact transient_det_mem_current F hinstr hcond htail ih h2 hpc hreg hcap hctl hlab

end Gabbro.Core.Goal.M1.Inout
