module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAuxA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The branch case of the acting classification for `p_mem` (assignment K3-W2b, split
  from `MemStepsActA.lean`): the branch on the allocation status register, the jump on
  the failure path, and the two value constants before the store. The taken branch goes
  to the value constants with the live cell; the fall-through goes to the failure jump
  with the empty handle, and the jump goes to the send loop.
-/
theorem cstep_mem_act_branch {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : ((u.ctl 0).pc = base + 2 ∧ i = .branch 8 (base + 4)) ∨
      ((u.ctl 0).pc = base + 3 ∧ i = .jump (base + 9)) ∨
      ((u.ctl 0).pc = base + 4 ∧ i = .const 2 7) ∨
      ((u.ctl 0).pc = base + 5 ∧ i = .const 4 0))
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code txt))
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      u.wallTimeline i r l) :
    MemInv base ⟨Step.apply (applyOpt u.ref r) (.tick 0
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i)) i.readsArrival),
      upd u.ctl 0 l,
      upd u.uarch (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i)),
      u.timeline ++ [(0, (applyOpt u.ref r).dom 0,
        h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))]⟩ ∧
    @MemEvForm base u (some (.act 0 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      (h.timingCell (u.ref.dom 0))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
      i.readsArrival)) ∧
    (∀ st ∈ CEv.emit (some (.act 0 r (visibleTo u.ref r)
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      (h.timingCell (u.ref.dom 0))
      (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
      i.readsArrival)), AllowedStepMem st) := by
  have hu0 := hu
  obtain ⟨href, hpcInv, hpcOther, hctlInv, hpcbase, hreg0, hreg2a, hreg2b, hreg3a,
    hreg3b, hreg3c, hfreed, hcellInv⟩ := hu
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14,
    hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28,
    hr29, hr30, hr31, hr32⟩ := href
  have hrefFull : MemRefInv u.ref := ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9,
    hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23,
    hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31, hr32⟩
  obtain ⟨hlab, hrel, hmsg, hmsgLab, htaken, hctlList, hcapO, hcapLab, hreg4, hreg1,
    hregO⟩ := hctlInv
  have hctlInvFull : MemCtlInv (u.ctl 0) := ⟨hlab, hrel, hmsg, hmsgLab, htaken,
    hctlList, hcapO, hcapLab, hreg4, hreg1, hregO⟩
  have haj := RefAB.ctl_atJoin_fields_gen (M.code txt) (l := u.ctl 0)
  have hregAJ : ∀ x, ((u.ctl 0).atJoin (M.code txt)).reg x = (u.ctl 0).reg x := haj.2.1
  have hlabAJ : ∀ x, ((u.ctl 0).atJoin (M.code txt)).lab x = (u.ctl 0).lab x := haj.2.2.1
  have hctlAJ : MemCtlInv ((u.ctl 0).atJoin (M.code txt)) :=
    memCtlInv_atJoin hctlInvFull _
  have hctlLabAJ : ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 :=
    memCtlLab_eq_zero hctlAJ.2.2.2.2.2.1
  have hshapeTick : ∀ (s : State) (dc : Ctx) (d : Nat) (rd : Bool),
      (Step.apply s (.tick dc d rd)).shapeLab = s.shapeLab := fun s dc d rd => rfl
  have hshapeAlloc : ∀ (s : State) (c : Ctx) (bs sz lb pu d shp : Nat) (kd : Kind)
      (ly : Nat → Option (Nat × Nat)) (ex : Bool),
      (Step.apply s (.alloc c bs sz lb kd pu d ly ex shp)).shapeLab = s.shapeLab ||| shp :=
    fun s c bs sz lb pu d shp kd ly ex => rfl
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hinstr
  · -- branch on the status at base + 2
    cases hexec with
    | branchTaken _ _ hne =>
      have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).branched 8
          (base + 4))) 0).pc = base + 4 := rfl
      obtain (⟨b, g, hcap1, hcellb, hheld, hb512, hreg8eq1, -, hword0, hword7, -⟩ |
        ⟨-, hreg8eq0, -, -, -, -⟩) := hcellInv.2 (by omega)
      · set d := h.dur (.branch 8 (base + 4)) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.branch 8 (base + 4))) with hd
        set cell := h.timingCell (u.ref.dom 0) with hcell
        set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.branch 8 (base + 4))
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).branched 8 (base + 4))
            (.branch 8 (base + 4))) with hw
        refine ⟨⟨memRefInv_tick hrefFull 0 _ false,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc')))), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_⟩, Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)), ?_⟩
        · intro c hc
          simp only [upd, hc, ↓reduceIte]
          exact hpcOther c hc
        · exact memCtlInv_branched hctlAJ
        · intro hbad
          have hcontra : base + 4 = base := hpc'.symm.trans hbad
          omega
        · intro _
          show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
          rw [hregAJ 0]
          exact hreg0 (by omega)
        · intro hbad
          rw [hpc'] at hbad
          rcases hbad with hbad | hbad | hbad | hbad <;> omega
        · intro hle
          obtain ⟨hle1, -⟩ := hle
          rw [hpc'] at hle1
          omega
        · intro _
          show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
          rw [hregAJ 3]
          exact hreg3a (by omega)
        · intro hbad
          rw [hpc'] at hbad
          omega
        · intro hle
          rw [hpc'] at hle
          omega
        · intro hbad
          rw [hpc'] at hbad
          rcases hbad with hbad | hbad <;> omega
        · refine ⟨?_, ?_⟩
          · rw [hshapeTick]
            exact hcellInv.1
          · intro _
            refine Or.inl ⟨b, g, ?_, hcellb, hheld, hb512, ?_, ?_, ?_, ?_, ?_⟩
            · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
              rw [haj.2.2.2.1 1]
              exact hcap1
            · show ((u.ctl 0).atJoin (M.code txt)).reg 8 = 1
              rw [hregAJ 8]
              exact hreg8eq1
            · intro hc
              rw [hpc'] at hc
              omega
            · intro _
              exact hword0 (by omega)
            · intro hle
              rw [hpc'] at hle
              omega
            · intro hle
              rw [hpc'] at hle
              omega
        · simp only [visibleTo, Instr.readsArrival]
        · apply allowed_emit_mem
          exact Or.inr (Or.inr (Or.inl ⟨d, cell, w,
            by simp only [visibleTo, Instr.readsArrival], hpc⟩))
      · exfalso
        have h1 : ((u.ctl 0).atJoin (M.code txt)).reg 8 = 0 := by
          rw [hregAJ 8]
          exact hreg8eq0
        exact hne h1
    | branchNext _ _ heq =>
      have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).branched 8
          (((u.ctl 0).atJoin (M.code txt)).pc + 1))) 0).pc = base + 3 := by
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
        rw [haj.1, hpc]
      obtain (⟨-, -, -, -, -, -, hreg8eq1, -, -, -, -⟩ |
        ⟨hcap0, hreg8eq0, hreg2eq0, hreg3eq0, hfreedall, -⟩) := hcellInv.2 (by omega)
      · exfalso
        have h1 : ((u.ctl 0).atJoin (M.code txt)).reg 8 = 1 := by
          rw [hregAJ 8]
          exact hreg8eq1
        omega
      · set d := h.dur (.branch 8 (base + 4)) (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.branch 8 (base + 4))) with hd
        set cell := h.timingCell (u.ref.dom 0) with hcell
        set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.branch 8 (base + 4))
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).branched 8
            (((u.ctl 0).atJoin (M.code txt)).pc + 1)) (.branch 8 (base + 4))) with hw
        refine ⟨⟨memRefInv_tick hrefFull 0 _ false,
          Or.inr (Or.inr (Or.inr (Or.inl hpc'))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_⟩, Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)), ?_⟩
        · intro c hc
          simp only [upd, hc, ↓reduceIte]
          exact hpcOther c hc
        · exact memCtlInv_branched hctlAJ
        · intro hbad
          have hcontra : base + 3 = base := hpc'.symm.trans hbad
          omega
        · intro _
          show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
          rw [hregAJ 0]
          exact hreg0 (by omega)
        · intro _
          show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 0
          rw [hregAJ 2]
          exact hreg2eq0
        · intro hle
          obtain ⟨hle1, -⟩ := hle
          rw [hpc'] at hle1
          omega
        · intro _
          show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
          rw [hregAJ 3]
          exact hreg3eq0
        · intro hbad
          rw [hpc'] at hbad
          omega
        · intro _
          refine Or.inl ?_
          show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
          rw [hregAJ 3]
          exact hreg3eq0
        · intro hbad
          rw [hpc'] at hbad
          rcases hbad with hbad | hbad <;> omega
        · refine ⟨?_, ?_⟩
          · rw [hshapeTick]
            exact hcellInv.1
          · intro _
            refine Or.inr ⟨?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl hpc')⟩
            · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = noCap
              rw [haj.2.2.2.1 1]
              exact hcap0
            · show ((u.ctl 0).atJoin (M.code txt)).reg 8 = 0
              rw [hregAJ 8]
              exact hreg8eq0
            · show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 0
              rw [hregAJ 2]
              exact hreg2eq0
            · show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
              rw [hregAJ 3]
              exact hreg3eq0
            · intro l cell hl
              exact hfreedall l cell hl
        · simp only [visibleTo, Instr.readsArrival]
        · apply allowed_emit_mem
          exact Or.inr (Or.inr (Or.inl ⟨d, cell, w,
            by simp only [visibleTo, Instr.readsArrival], hpc⟩))
  · -- jump on failure at base + 3
    cases hexec
    have hpc' : ((upd u.ctl 0 { ((u.ctl 0).atJoin (M.code txt)) with
        pc := base + 9 }) 0).pc = base + 9 := rfl
    obtain (⟨-, -, -, -, -, -, -, hpcne3, -, -, -⟩ |
      ⟨hcap0, hreg8eq0, hreg2eq0, hreg3eq0, hfreedall, -⟩) := hcellInv.2 (by omega)
    · exact (hpcne3 hpc).elim
    · set d := h.dur (.jump (base + 9)) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.jump (base + 9))) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 9))
        (touchOf (u.ctl 0) { ((u.ctl 0).atJoin (M.code txt)) with pc := base + 9 }
          (.jump (base + 9))) with hw
      refine ⟨⟨memRefInv_tick hrefFull 0 _ false,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl hpc'))))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))), ?_⟩
      · intro c hc
        simp only [upd, hc, ↓reduceIte]
        exact hpcOther c hc
      · exact hctlAJ
      · intro hbad
        have hcontra : base + 9 = base := hpc'.symm.trans hbad
        omega
      · intro _
        show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
        rw [hregAJ 0]
        exact hreg0 (by omega)
      · intro hbad
        rw [hpc'] at hbad
        rcases hbad with hbad | hbad | hbad | hbad <;> omega
      · intro hle
        obtain ⟨-, hle2⟩ := hle
        rw [hpc'] at hle2
        omega
      · intro hle
        rw [hpc'] at hle
        omega
      · intro hbad
        rw [hpc'] at hbad
        omega
      · intro _
        refine Or.inl ?_
        show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
        rw [hregAJ 3]
        exact hreg3eq0
      · intro hbad
        rw [hpc'] at hbad
        rcases hbad with hbad | hbad <;> omega
      · refine ⟨?_, ?_⟩
        · rw [hshapeTick]
          exact hcellInv.1
        · intro _
          refine Or.inr ⟨?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl hpc'))⟩
          · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = noCap
            rw [haj.2.2.2.1 1]
            exact hcap0
          · show ((u.ctl 0).atJoin (M.code txt)).reg 8 = 0
            rw [hregAJ 8]
            exact hreg8eq0
          · show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 0
            rw [hregAJ 2]
            exact hreg2eq0
          · show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
            rw [hregAJ 3]
            exact hreg3eq0
          · intro l cell hl
            exact hfreedall l cell hl
      · simp only [visibleTo, Instr.readsArrival]
      · apply allowed_emit_mem
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
          by simp only [visibleTo, Instr.readsArrival], hpc⟩)))
  · -- const 2 7 at base + 4
    cases hexec
    have hcorr := hcellInv.2 (by omega)
    obtain (⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hreg8eq1, -, hword0, hword7, -⟩ | ⟨-, -, -, -, -, hpcdisj⟩) := hcorr
    · have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 2 7
          ((u.ctl 0).atJoin (M.code txt)).ctlLab).next) 0).pc = base + 5 := by
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 5
        rw [haj.1, hpc]
      set d := h.dur (.const 2 7) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 2 7)) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 2 7)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 2 7
            ((u.ctl 0).atJoin (M.code txt)).ctlLab).next (.const 2 7)) with hw
      refine ⟨⟨memRefInv_tick hrefFull 0 _ false,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc'))))), ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))))))
          ))))))))), ?_⟩
      · intro c hc
        simp only [upd, hc, ↓reduceIte]
        exact hpcOther c hc
      · have hctl' : MemCtlInv (((u.ctl 0).atJoin (M.code txt)).set 2 7
            ((u.ctl 0).atJoin (M.code txt)).ctlLab).next := by
          rw [hctlLabAJ]
          exact memCtlInv_set_next_zero hctlAJ (Or.inl (by omega)) (by omega)
            (Or.inr (Or.inl rfl))
        exact hctl'
      · intro hbad
        have hcontra : base + 5 = base := hpc'.symm.trans hbad
        omega
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 2 (7 % 2 ^ 64) 0 = 512
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2), hregAJ 0]
        exact hreg0 (by omega)
      · intro hbad
        rw [hpc'] at hbad
        rcases hbad with hbad | hbad | hbad | hbad <;> omega
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 2 (7 % 2 ^ 64) 2 = 7
        rw [updAtSelf]
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 2 (7 % 2 ^ 64) 3 = 0
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 2), hregAJ 3]
        exact hreg3a (by omega)
      · intro hbad
        rw [hpc'] at hbad
        omega
      · intro hle
        rw [hpc'] at hle
        omega
      · intro hbad
        rw [hpc'] at hbad
        rcases hbad with hbad | hbad <;> omega
      · refine ⟨?_, ?_⟩
        · rw [hshapeTick]
          exact hcellInv.1
        · intro _
          refine Or.inl ⟨b, g, ?_, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld,
            hb512, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
            rw [haj.2.2.2.1 1]
            exact hcap1
          · show upd ((u.ctl 0).atJoin (M.code txt)).reg 2 (7 % 2 ^ 64) 8 = 1
            rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 2), hregAJ 8]
            exact hreg8eq1
          · intro hc
            rw [hpc'] at hc
            omega
          · intro _
            exact hword0 (by omega)
          · intro hle
            rw [hpc'] at hle
            omega
          · intro hle
            rw [hpc'] at hle
            omega
      · simp only [visibleTo, Instr.readsArrival]
      · apply allowed_emit_mem
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
          by simp only [visibleTo, Instr.readsArrival], hpc⟩)))))))))))))))
    · exfalso
      rcases hpcdisj with hdisj | hdisj | hdisj | hdisj <;> omega
  · -- const 4 0 at base + 5
    cases hexec
    have hcorr := hcellInv.2 (by omega)
    obtain (⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hreg8eq1, -, hword0, hword7, -⟩ | ⟨-, -, -, -, -, hpcdisj⟩) := hcorr
    · have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 4 0
          ((u.ctl 0).atJoin (M.code txt)).ctlLab).next) 0).pc = base + 6 := by
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 6
        rw [haj.1, hpc]
      set d := h.dur (.const 4 0) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.const 4 0)) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 4 0)
          (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 4 0
            ((u.ctl 0).atJoin (M.code txt)).ctlLab).next (.const 4 0)) with hw
      refine ⟨⟨memRefInv_tick hrefFull 0 _ false,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc')))))), ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_,
          hpc⟩)))))))))))))))), ?_⟩
      · intro c hc
        simp only [upd, hc, ↓reduceIte]
        exact hpcOther c hc
      · have hctl' : MemCtlInv (((u.ctl 0).atJoin (M.code txt)).set 4 0
            ((u.ctl 0).atJoin (M.code txt)).ctlLab).next := by
          rw [hctlLabAJ]
          exact memCtlInv_set_next_zero hctlAJ (Or.inr rfl) (by omega)
            (Or.inr (Or.inr (Or.inr rfl)))
        exact hctl'
      · intro hbad
        have hcontra : base + 6 = base := hpc'.symm.trans hbad
        omega
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 4 (0 % 2 ^ 64) 0 = 512
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 4), hregAJ 0]
        exact hreg0 (by omega)
      · intro hbad
        rw [hpc'] at hbad
        rcases hbad with hbad | hbad | hbad | hbad <;> omega
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 4 (0 % 2 ^ 64) 2 = 7
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 4), hregAJ 2]
        exact hreg2b ⟨by omega, by omega⟩
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 4 (0 % 2 ^ 64) 3 = 0
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 4), hregAJ 3]
        exact hreg3a (by omega)
      · intro hbad
        rw [hpc'] at hbad
        omega
      · intro hle
        rw [hpc'] at hle
        omega
      · intro hbad
        rw [hpc'] at hbad
        rcases hbad with hbad | hbad <;> omega
      · refine ⟨?_, ?_⟩
        · rw [hshapeTick]
          exact hcellInv.1
        · intro _
          refine Or.inl ⟨b, g, ?_, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld,
            hb512, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
            rw [haj.2.2.2.1 1]
            exact hcap1
          · show upd ((u.ctl 0).atJoin (M.code txt)).reg 4 (0 % 2 ^ 64) 8 = 1
            rw [updAtOther _ _ (by omega : (8 : Nat) ≠ 4), hregAJ 8]
            exact hreg8eq1
          · intro hc
            rw [hpc'] at hc
            omega
          · intro _
            exact hword0 (by omega)
          · intro hle
            rw [hpc'] at hle
            omega
          · intro hle
            rw [hpc'] at hle
            omega
      · simp only [visibleTo, Instr.readsArrival]
      · apply allowed_emit_mem
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
          by simp only [visibleTo, Instr.readsArrival], hpc⟩))))))))))))))))
    · exfalso
      rcases hpcdisj with hdisj | hdisj | hdisj | hdisj <;> omega


end Gabbro.Core.Goal.M1.Inout
