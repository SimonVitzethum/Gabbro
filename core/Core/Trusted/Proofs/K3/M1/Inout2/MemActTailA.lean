module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAuxA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The tail case of the acting classification for `p_mem` (assignment K3-W2b, split from
  `MemStepsActA.lean`): the send and the loop jump. On the success path the send carries
  `512` at label `0` with register `3` holding `14`; on the failure path the same send
  loop is reached with register `3` holding `0` and no cell, and the empty handle is
  never used.
-/
theorem cstep_mem_act_tail {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : ((u.ctl 0).pc = base + 9 ∧ i = .send 0 0 0 0 false none) ∨
      ((u.ctl 0).pc = base + 10 ∧ i = .jump (base + 9)))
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
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hinstr
  · -- send at base + 9
    cases hexec
    have hreg0AJ : ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512 := by
      rw [hregAJ 0]
      exact hreg0 (by omega)
    have hlabel : joinLabel (joinLabel (joinLabel 0
        (((u.ctl 0).atJoin (M.code txt)).lab 0))
        (if false && ((u.ctl 0).atJoin (M.code txt)).rel 0 then 0
          else ((u.ctl 0).atJoin (M.code txt)).lab 0))
        ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
      have h1 : ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
        rw [hlabAJ 0]; exact hlab 0
      simp only [h1, hctlLabAJ, Bool.false_and, Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero]
    have hpc' : ((upd u.ctl 0 ((u.ctl 0).atJoin (M.code txt)).next) 0).pc = base + 10 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 10
      rw [haj.1, hpc]
    set d := h.dur (.send 0 0 0 0 false none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.send 0 0 0 0 false none)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 0 0 false none)
      (touchOf (u.ctl 0) ((u.ctl 0).atJoin (M.code txt)).next (.send 0 0 0 0 false none)) with hw
    simp only [hreg0AJ, hlabel, authMsg]
    simp only [Bool.false_and]
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, ?_,
      (fun c hc => by simp only [upd, hc, ↓reduceIte]; exact hpcOther c hc),
      memCtlInv_next hctlAJ,
      (fun hbad => by have hcontra : base + 10 = base := hpc'.symm.trans hbad; omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
      ?_, hpc⟩))))))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr hpc')))))))))
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
      exact hreg0AJ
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
      obtain (⟨-, -, -, -, -, -, -, -, -, -, hreg3ge⟩ |
        ⟨-, -, -, hreg3eq0, -, -⟩) := hcellInv.2 (by omega)
      · refine Or.inr ?_
        show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 14
        rw [hregAJ 3]
        exact hreg3ge (by omega)
      · refine Or.inl ?_
        show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
        rw [hregAJ 3]
        exact hreg3eq0
    · intro hbad
      rcases hbad with hbad | hbad
      · have hcontra : base + 10 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 10 = base + 1 := hpc'.symm.trans hbad
        omega
    · refine ⟨?_, ?_⟩
      · rw [hshapeTick]
        exact hcellInv.1
      · intro _
        obtain (⟨b, g, hcap1, hcellinfo, hheld, hb512, hreg8eq1, -, hword0, hword7,
          hreg3ge⟩ | ⟨hcap0, hreg8eq0, hreg2eq0, hreg3eq0, hfreedall, -⟩) :=
          hcellInv.2 (by omega)
        · refine Or.inl ⟨b, g, ?_, hcellinfo, hheld, hb512, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
            rw [haj.2.2.2.1 1]
            exact hcap1
          · show ((u.ctl 0).atJoin (M.code txt)).reg 8 = 1
            rw [hregAJ 8]
            exact hreg8eq1
          · intro hc
            rw [hpc'] at hc
            omega
          · intro hle
            rw [hpc'] at hle
            omega
          · intro _
            exact hword7 (by omega)
          · intro _
            show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 14
            rw [hregAJ 3]
            exact hreg3ge (by omega)
        · refine Or.inr ⟨?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr hpc'))⟩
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
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩)))))))
  · -- jump at base + 10
    cases hexec
    have hpc' : ((upd u.ctl 0 { ((u.ctl 0).atJoin (M.code txt)) with pc := base + 9 }) 0).pc =
        base + 9 := rfl
    set d := h.dur (.jump (base + 9)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 9))) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 9))
      (touchOf (u.ctl 0) { ((u.ctl 0).atJoin (M.code txt)) with pc := base + 9 }
        (.jump (base + 9))) with hw
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,
      cell, w, ?_, hpc⟩)))))))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl hpc')))))))))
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
      obtain (⟨-, -, -, -, -, -, -, -, -, -, hreg3ge⟩ |
        ⟨-, -, -, hreg3eq0, -, -⟩) := hcellInv.2 (by omega)
      · refine Or.inr ?_
        show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 14
        rw [hregAJ 3]
        exact hreg3ge (by omega)
      · refine Or.inl ?_
        show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 0
        rw [hregAJ 3]
        exact hreg3eq0
    · intro hbad
      rcases hbad with hbad | hbad
      · have hcontra : base + 9 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 9 = base + 1 := hpc'.symm.trans hbad
        omega
    · refine ⟨?_, ?_⟩
      · rw [hshapeTick]
        exact hcellInv.1
      · intro _
        obtain (⟨b, g, hcap1, hcellinfo, hheld, hb512, hreg8eq1, -, hword0, hword7,
          hreg3ge⟩ | ⟨hcap0, hreg8eq0, hreg2eq0, hreg3eq0, hfreedall, -⟩) :=
          hcellInv.2 (by omega)
        · refine Or.inl ⟨b, g, ?_, hcellinfo, hheld, hb512, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
            rw [haj.2.2.2.1 1]
            exact hcap1
          · show ((u.ctl 0).atJoin (M.code txt)).reg 8 = 1
            rw [hregAJ 8]
            exact hreg8eq1
          · intro hc
            rw [hpc'] at hc
            omega
          · intro hle
            rw [hpc'] at hle
            omega
          · intro _
            exact hword7 (by omega)
          · intro _
            show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 14
            rw [hregAJ 3]
            exact hreg3ge (by omega)
        · refine Or.inr ⟨?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl hpc'))⟩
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
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩))))))))


end Gabbro.Core.Goal.M1.Inout
