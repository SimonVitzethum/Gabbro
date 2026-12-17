module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAuxA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The prologue case of the acting classification for `p_mem` (assignment K3-W2b, split
  from `MemStepsActA.lean`): the size constant and the `allocS` with both outcomes. The
  allocation may fail in an invariant state; the failure outcome leaves the empty handle
  and the status `0`. The branch on the status, the failure jump and the value constants
  are in `MemActBranchA`.
-/
theorem cstep_mem_act_prolog {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : ((u.ctl 0).pc = base ∧ i = .const 0 512) ∨
      ((u.ctl 0).pc = base + 1 ∧
        i = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false))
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
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hinstr
  · -- const 0 512 at base
    cases hexec
    have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 0 512
        ((u.ctl 0).atJoin (M.code txt)).ctlLab).next) 0).pc = base + 1 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 1
      rw [haj.1, hpc]
    set d := h.dur (.const 0 512) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 0 512)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 512)

        (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 0 512
          ((u.ctl 0).atJoin (M.code txt)).ctlLab).next (.const 0 512)) with hw
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, Or.inr (Or.inl hpc'), ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ⟨d, cell, w, ?_, hpc⟩, ?_⟩
    · intro c hc
      simp only [upd, hc, ↓reduceIte]
      exact hpcOther c hc
    · have hctl' : MemCtlInv (((u.ctl 0).atJoin (M.code txt)).set 0 512
          ((u.ctl 0).atJoin (M.code txt)).ctlLab).next := by
        rw [hctlLabAJ]
        exact memCtlInv_set_next_zero hctlAJ (Or.inl (by omega)) (by omega)
          (Or.inl rfl)
      exact hctl'
    · intro hbad
      have hcontra : base + 1 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (512 % 2 ^ 64) 0 = 512
      rw [updAtSelf]
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (512 % 2 ^ 64) 2 = 0
      rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 0), hregAJ 2]
      exact (hpcbase hpc).2.1
    · intro hle
      obtain ⟨hle1, -⟩ := hle
      rw [hpc'] at hle1
      omega
    · intro hle
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 0 (512 % 2 ^ 64) 3 = 0
      rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 0), hregAJ 3]
      exact (hpcbase hpc).2.2.1
    · intro hbad
      rw [hpc'] at hbad
      omega
    · intro hle
      rw [hpc'] at hle
      omega
    · intro _
      exact hfreed (Or.inl hpc)
    · refine ⟨?_, ?_⟩
      · rw [hshapeTick]
        exact hcellInv.1
      · intro hle
        rw [hpc'] at hle
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inl ⟨d, cell, w, by simp only [visibleTo, Instr.readsArrival], hpc⟩
  · -- allocS at base + 1
    have hreg0AJ : ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512 := by
      rw [hregAJ 0]
      exact hreg0 (by omega)
    have hlab0AJ : ((u.ctl 0).atJoin (M.code txt)).lab 0 = 0 := by
      rw [hlabAJ 0]
      exact hlab 0
    have hfreed' : ∀ l cell, u.ref.cells l = some cell → cell.state = .freed :=
      hfreed (Or.inr hpc)
    cases hexec
    · rename_i b hpos halign hdisj hfreed0 hbound hdur
      rw [hreg0AJ] at hbound
      simp only [hreg0AJ]
      have hJ : joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
          ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab = 0 := by
        have hshape0 : u.ref.shapeLab = 0 := hcellInv.1
        simp only [hlab0AJ, hctlLabAJ, hshape0, joinLabel_zero_zero]
      set d := h.dur (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0)))
          (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
          (touchOf (u.ctl 0) (((((u.ctl 0).atJoin (M.code txt)).withCap 1
            ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩).withCapLab 1
            (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab)).set 8 1
            (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab))
            (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) with hw
      have hpc' : ((upd u.ctl 0 (((((u.ctl 0).atJoin (M.code txt)).withCap 1
          ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩).withCapLab 1
          (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab)).set 8 1
          (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab))) 0).pc =
          base + 2 := by
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
        rw [haj.1, hpc]
      have hkeep : u.ref.keeps 0 b 512 0 .data false = false := by
        cases hcb : u.ref.cells b with
        | none => simp only [State.keeps, hr5, hcb]
        | some cell => simp only [State.keeps, hr5, hcb]
      refine ⟨⟨memRefInv_tick (memRefInv_allocStep (d := d) hrefFull hbound hfreed') 0 _ false,
        Or.inr (Or.inr (Or.inl hpc')), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inl ⟨b, d, joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
          ((u.ctl 0).atJoin (M.code txt)).ctlLab, cell, w, ?_, hpc, hbound⟩), ?_⟩
      · intro c hc
        simp only [upd, hc, ↓reduceIte]
        exact hpcOther c hc
      · rw [hJ]
        exact memCtlInv_allocS hctlAJ rfl (Or.inr rfl)
      · intro hbad
        have hcontra : base + 2 = base := hpc'.symm.trans hbad
        omega
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (1 % 2 ^ 64) 0 = 512
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8), hregAJ 0]
        exact hreg0 (by omega)
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (1 % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 8), hregAJ 2]
        exact hreg2a (Or.inr (Or.inl hpc))
      · intro hle
        obtain ⟨hle1, -⟩ := hle
        rw [hpc'] at hle1
        omega
      · intro hle
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (1 % 2 ^ 64) 3 = 0
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 8), hregAJ 3]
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
          show (Step.apply u.ref (.alloc 0 b 512 0 .data 0 d (fun _ => some (0, 1)) false
            (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab))).shapeLab = 0
          rw [hshapeAlloc, hcellInv.1]
          have hshp : joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
            simp only [hlab0AJ, hctlLabAJ, joinLabel_zero_zero]
          rw [hshp]
          exact joinLabel_zero_zero
        · intro _
          refine Or.inl ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), ?_, ?_, ?_,
            hbound, ?_, ?_, ?_, ?_, ?_⟩
          · show upd ((u.ctl 0).atJoin (M.code txt)).cap 1
              ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩ 1 =
              ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩
            rw [updAtSelf]
          · exact ⟨_, by change upd u.ref.cells b (some _) b = some _; rw [updAtSelf],
              rfl, rfl, rfl⟩
          · exact List.mem_cons_self
          · show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (1 % 2 ^ 64) 8 = 1
            rw [updAtSelf]
          · intro hc
            rw [hpc'] at hc
            omega
          · intro _
            show (if u.ref.keeps 0 b 512 0 .data false = false ∧ b ≤ b ∧ b < b + 512
              then 0 else u.ref.word b) = 0
            rw [if_pos ⟨by rw [hkeep], Nat.le_refl b, by omega⟩]
          · intro hle
            rw [hpc'] at hle
            omega
          · intro hle
            rw [hpc'] at hle
            omega
      · simp only [visibleTo, hr25, kindOf, List.contains, List.elem, Instr.readsArrival]
      · apply allowed_emit_mem
        exact Or.inr (Or.inl ⟨b, d, joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab, cell, w,
          by simp only [visibleTo, hr25, kindOf, List.contains, List.elem,
            Instr.readsArrival], hpc, hbound⟩)
    · have hJ : joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
          ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab = 0 := by
        have hshape0 : u.ref.shapeLab = 0 := hcellInv.1
        simp only [hlab0AJ, hctlLabAJ, hshape0, joinLabel_zero_zero]
      set d := h.dur (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0)))
          (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)
          (touchOf (u.ctl 0) (((((u.ctl 0).atJoin (M.code txt)).withCap 1
            noCap).withCapLab 1
            (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab)).set 8 0
            (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab))
            (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false)) with hw
      have hpc' : ((upd u.ctl 0 (((((u.ctl 0).atJoin (M.code txt)).withCap 1
          noCap).withCapLab 1
          (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab)).set 8 0
          (joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab) u.ref.shapeLab))) 0).pc =
          base + 2 := by
        show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 2
        rw [haj.1, hpc]
      refine ⟨⟨memRefInv_tick hrefFull 0 _ false, Or.inr (Or.inr (Or.inl hpc')), ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)))))))))))))),
        ?_⟩
      · intro c hc
        simp only [upd, hc, ↓reduceIte]
        exact hpcOther c hc
      · rw [hJ]
        exact memCtlInv_allocS hctlAJ rfl (Or.inl rfl)
      · intro hbad
        have hcontra : base + 2 = base := hpc'.symm.trans hbad
        omega
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (0 % 2 ^ 64) 0 = 512
        rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 8), hregAJ 0]
        exact hreg0 (by omega)
      · intro _
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (0 % 2 ^ 64) 2 = 0
        rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 8), hregAJ 2]
        exact hreg2a (Or.inr (Or.inl hpc))
      · intro hle
        obtain ⟨hle1, -⟩ := hle
        rw [hpc'] at hle1
        omega
      · intro hle
        show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (0 % 2 ^ 64) 3 = 0
        rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 8), hregAJ 3]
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
          refine Or.inr ⟨?_, ?_, ?_, ?_, ?_, Or.inl hpc'⟩
          · show upd ((u.ctl 0).atJoin (M.code txt)).cap 1 noCap 1 = noCap
            rw [updAtSelf]
          · show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (0 % 2 ^ 64) 8 = 0
            rw [updAtSelf]
            exact Nat.zero_mod _
          · show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (0 % 2 ^ 64) 2 = 0
            rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 8), hregAJ 2]
            exact hreg2a (Or.inr (Or.inl hpc))
          · show upd ((u.ctl 0).atJoin (M.code txt)).reg 8 (0 % 2 ^ 64) 3 = 0
            rw [updAtOther _ _ (by omega : (3 : Nat) ≠ 8), hregAJ 3]
            exact hreg3a (by omega)
          · intro l cell hl
            exact hfreed' l cell hl
      · simp only [visibleTo, hr25, kindOf, List.contains, List.elem, Instr.readsArrival]
      · apply allowed_emit_mem
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
          by simp only [visibleTo, hr25, kindOf, List.contains, List.elem,
            Instr.readsArrival], hpc⟩))))))))))))))

end Gabbro.Core.Goal.M1.Inout
