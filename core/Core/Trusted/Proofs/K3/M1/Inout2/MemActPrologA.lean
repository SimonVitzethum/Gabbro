module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAuxA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The prologue case of the acting classification for `p_mem` (assignment K3-W2b, split
  from `MemStepsActA.lean`): the two constants and the allocation before the store. The
  allocation cannot fail in an invariant state (base `0` admits the 512-word cell).
-/
theorem cstep_mem_act_prolog {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : ((u.ctl 0).pc = base ∧ i = .const 0 512) ∨
      ((u.ctl 0).pc = base + 1 ∧
        i = .alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) ∨
      ((u.ctl 0).pc = base + 2 ∧ i = .const 2 7) ∨
      ((u.ctl 0).pc = base + 3 ∧ i = .const 4 0))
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
    hreg3b, hreg3c, hfreed, hcell⟩ := hu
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
  have haj := ctl_atJoin_fields hctlList (M.code txt)
  have hregAJ : ∀ x, ((u.ctl 0).atJoin (M.code txt)).reg x = (u.ctl 0).reg x := haj.2.1
  have hlabAJ : ∀ x, ((u.ctl 0).atJoin (M.code txt)).lab x = (u.ctl 0).lab x := haj.2.2.1
  have hctlLabAJ : ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hctlAJ : MemCtlInv ((u.ctl 0).atJoin (M.code txt)) :=
    memCtlInv_atJoin hctlInvFull _
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := hinstr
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
      rw [hpc'] at hle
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
    · intro hle
      rw [hpc'] at hle
      omega
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inl ⟨d, cell, w, by simp only [visibleTo, Instr.readsArrival], hpc⟩
  · -- alloc at base + 1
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
      set d := h.dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)) with hd
      set cell := h.timingCell (u.ref.dom 0) with hcell
      set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)

          (touchOf (u.ctl 0) ((((u.ctl 0).atJoin (M.code txt)).withCap 1
            ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩).withCapLab 1
            (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
              ((u.ctl 0).atJoin (M.code txt)).ctlLab))
            (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)) with hw
      have hpc' : ((upd u.ctl 0 ((((u.ctl 0).atJoin (M.code txt)).withCap 1
          ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩).withCapLab 1
          (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab))) 0).pc = base + 2 := by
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
      · have hcl : joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
          simp only [hlab0AJ, hctlLabAJ, joinLabel_zero_zero]
        rw [hcl]
        exact memCtlInv_allocCtl hctlAJ rfl
      · intro hbad
        have hcontra : base + 2 = base := hpc'.symm.trans hbad
        omega
      · intro _
        show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
        exact hreg0AJ
      · intro _
        show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 0
        rw [hregAJ 2]
        exact hreg2a (Or.inr (Or.inl hpc))
      · intro hle
        rw [hpc'] at hle
        omega
      · intro hle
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
      · intro _
        refine ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), ?_, ?_, ?_,
          hbound, ?_, ?_⟩
        · show upd ((u.ctl 0).atJoin (M.code txt)).cap 1
            ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩ 1 =
            ⟨b, (u.ref.cells b).elim 0 (fun cell => cell.gen + 1), true⟩
          rw [updAtSelf]
        · exact ⟨_, by change upd u.ref.cells b (some _) b = some _; rw [updAtSelf], rfl, rfl, rfl⟩
        · exact List.mem_cons_self
        · intro _
          show (if u.ref.keeps 0 b 512 0 .data false = false ∧ b ≤ b ∧ b < b + 512
            then 0 else u.ref.word b) = 0
          rw [if_pos ⟨by rw [hkeep], Nat.le_refl b, by omega⟩]
        · intro hle
          rw [hpc'] at hle
          omega
      · simp only [visibleTo, hr25, kindOf, List.contains, List.elem, Instr.readsArrival]
      · apply allowed_emit_mem
        exact Or.inr (Or.inl ⟨b, d, joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 0)
            ((u.ctl 0).atJoin (M.code txt)).ctlLab, cell, w,
          by simp only [visibleTo, hr25, kindOf, List.contains, List.elem,
            Instr.readsArrival], hpc, hbound⟩)
    · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      rcases hfail with hzero | hno
      · rw [hreg0AJ] at hzero
        omega
      · exfalso
        apply hno
        refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
        · intro _ _
          exact Nat.zero_mod _
        · intro l cell hl hne
          exact (hne (hfreed' l cell hl)).elim
        · intro cell hl
          exact hfreed' 0 cell hl
        · omega
        · intro l n hl
          rw [hr5] at hl
          cases hl
  · -- const 2 7 at base + 2
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 2 7
        ((u.ctl 0).atJoin (M.code txt)).ctlLab).next) 0).pc = base + 3 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 3
      rw [haj.1, hpc]
    set d := h.dur (.const 2 7) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 2 7)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 2 7)

        (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 2 7
          ((u.ctl 0).atJoin (M.code txt)).ctlLab).next (.const 2 7)) with hw
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, Or.inr (Or.inr (Or.inr (Or.inl hpc'))), ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩)), ?_⟩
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
      have hcontra : base + 3 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 2 (7 % 2 ^ 64) 0 = 512
      rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 2), hregAJ 0]
      exact hreg0 (by omega)
    · intro hbad
      rw [hpc'] at hbad
      rcases hbad with hbad | hbad | hbad <;> omega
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
    · intro _
      refine ⟨b, g, ?_, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512, ?_, ?_⟩
      · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
        rw [haj.2.2.2.2.1 1]
        exact hcap1
      · intro _
        exact hword0 (by omega)
      · intro hle
        rw [hpc'] at hle
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩))
  · -- const 4 0 at base + 3
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 4 0
        ((u.ctl 0).atJoin (M.code txt)).ctlLab).next) 0).pc = base + 4 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 4
      rw [haj.1, hpc]
    set d := h.dur (.const 4 0) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.const 4 0)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 4 0)

        (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 4 0
          ((u.ctl 0).atJoin (M.code txt)).ctlLab).next (.const 4 0)) with hw
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_, hpc⟩))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc'))))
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
      have hcontra : base + 4 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 4 (0 % 2 ^ 64) 0 = 512
      rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 4), hregAJ 0]
      exact hreg0 (by omega)
    · intro hbad
      rw [hpc'] at hbad
      rcases hbad with hbad | hbad | hbad <;> omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 4 (0 % 2 ^ 64) 2 = 7
      rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 4), hregAJ 2]
      exact hreg2b (by omega)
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
    · intro _
      refine ⟨b, g, ?_, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512, ?_, ?_⟩
      · show ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩
        rw [haj.2.2.2.2.1 1]
        exact hcap1
      · intro _
        exact hword0 (by omega)
      · intro hle
        rw [hpc'] at hle
        omega
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩)))

end Gabbro.Core.Goal.M1.Inout
