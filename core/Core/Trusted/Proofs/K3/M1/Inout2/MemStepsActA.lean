module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemAuxA
public import Core.Trusted.Proofs.K3.M1.Inout2.MemActPrologA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The acting case of the step classification for `p_mem` over machine A (assignment
  K3-W2b): from an invariant state, an ``act`` step of context `0` is one of the nine
  body instructions at its address. The allocation cannot fail in an invariant state
  (base `0` always admits the 512-word cell: every cell present is freed, and no
  durable region is declared), the store and load go through the allocated handle at
  offset `0`, the addition makes `14`, and the send carries `512` at label `0`.
-/

/-- Step classification, acting case, for `p_mem` over machine A. -/
theorem cstep_mem_act {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : MemInv base u) {i : Instr} {r : Option Step} {l : Ctl}
    (hout : (M.decl txt).outside 0 = false) (hstarted : u.ref.started 0 = true)
    (hended : u.ref.ended 0 = false)
    (hinstr : (M.code txt).instr (u.ctl 0).pc = some i)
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
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
    ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := F.instrCases _ _ hinstr
  · exact cstep_mem_act_prolog F hf hc hu0 hout hstarted hended (Or.inl ⟨hpc, rfl⟩) hexec
  · exact cstep_mem_act_prolog F hf hc hu0 hout hstarted hended
      (Or.inr (Or.inl ⟨hpc, rfl⟩)) hexec
  · exact cstep_mem_act_prolog F hf hc hu0 hout hstarted hended
      (Or.inr (Or.inr (Or.inl ⟨hpc, rfl⟩))) hexec
  · exact cstep_mem_act_prolog F hf hc hu0 hout hstarted hended
      (Or.inr (Or.inr (Or.inr ⟨hpc, rfl⟩))) hexec
  · -- store at base + 4
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hcapAJ1 : ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩ := by
      rw [haj.2.2.2.2.1 1]
      exact hcap1
    have hreg4AJ : ((u.ctl 0).atJoin (M.code txt)).reg 4 = 0 := by
      rw [hregAJ 4]
      exact hreg4
    have haddr : ((u.ctl 0).atJoin (M.code txt)).addr 1 4 = b := by
      show wrapLoc ((((u.ctl 0).atJoin (M.code txt)).cap 1).loc +
        ((u.ctl 0).atJoin (M.code txt)).reg 4) = b
      rw [hcapAJ1, hreg4AJ]
      show (b + 0) % 2 ^ 64 = b
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0:Nat) < 512 by omega)) hb512)
    have hreg2AJ : ((u.ctl 0).atJoin (M.code txt)).reg 2 = 7 := by
      rw [hregAJ 2]
      exact hreg2b (by omega)
    have hlabel : joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 2)
        (((u.ctl 0).atJoin (M.code txt)).lab 4))
        (joinLabel (((u.ctl 0).atJoin (M.code txt)).capLab 1)
          ((u.ctl 0).atJoin (M.code txt)).ctlLab) = 0 := by
      have h1 : ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 := by
        rw [hlabAJ 2]; exact hlab 2
      have h2 : ((u.ctl 0).atJoin (M.code txt)).lab 4 = 0 := by
        rw [hlabAJ 4]; exact hlab 4
      have h3 : ((u.ctl 0).atJoin (M.code txt)).capLab 1 = 0 := hcapLab 1
      simp only [h1, h2, h3, hctlLabAJ, joinLabel_zero_zero]
    have hpc' : ((upd u.ctl 0 ((u.ctl 0).atJoin (M.code txt)).next) 0).pc = base + 5 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 5
      rw [haj.1, hpc]
    set d := h.dur (.store 1 4 2 .sc 0 1 none) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.store 1 4 2 .sc 0 1 none)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.store 1 4 2 .sc 0 1 none)
      (touchOf (u.ctl 0) ((u.ctl 0).atJoin (M.code txt)).next (.store 1 4 2 .sc 0 1 none)) with hw
    simp only [hcapAJ1, haddr, hreg2AJ, hlabel]
    refine ⟨⟨memRefInv_tick (memRefInv_storeStep (g := g) (d := d) (L 
      := 0) hrefFull (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0:Nat) < 512 by omega)) hb512)
        rfl) 0 _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, d, cell, w, ?_, hpc, hcap1⟩)))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc')))))
    · intro c hc
      simp only [upd, hc, ↓reduceIte]
      exact hpcOther c hc
    · exact memCtlInv_next hctlAJ
    · intro hbad
      have hcontra : base + 5 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
      rw [hregAJ 0]
      exact hreg0 (by omega)
    · intro hbad
      rw [hpc'] at hbad
      rcases hbad with hbad | hbad | hbad <;> omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 7
      exact hreg2AJ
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
      rcases hbad with hbad | hbad
      · have hcontra : base + 5 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 5 = base + 1 := hpc'.symm.trans hbad
        omega
    · intro _
      refine ⟨b, g, hcapAJ1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
        ?_, ?_⟩
      · intro hle
        rw [hpc'] at hle
        omega
      · intro _
        show upd u.ref.word b 7 b = 7
        rw [updAtSelf]
    · simp only [visibleTo, Order.atomic, Bool.true_or, authMsg, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, d, cell, w,
        by simp only [visibleTo, Order.atomic, Bool.true_or, authMsg, Instr.readsArrival],
        hpc, hcap1⟩))))
  · -- load at base + 5
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hcapAJ1 : ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩ := by
      rw [haj.2.2.2.2.1 1]
      exact hcap1
    have hreg4AJ : ((u.ctl 0).atJoin (M.code txt)).reg 4 = 0 := by
      rw [hregAJ 4]
      exact hreg4
    have haddr : ((u.ctl 0).atJoin (M.code txt)).addr 1 4 = b := by
      show wrapLoc ((((u.ctl 0).atJoin (M.code txt)).cap 1).loc +
        ((u.ctl 0).atJoin (M.code txt)).reg 4) = b
      rw [hcapAJ1, hreg4AJ]
      show (b + 0) % 2 ^ 64 = b
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0:Nat) < 512 by omega)) hb512)
    have hwordb : u.ref.word b = 7 := hword7 (by omega)
    have hcellLabel : cellLabel u.ref ⟨b, g, true⟩ = 0 := by
      show (u.ref.cells b).elim 0 Cell.label = 0
      rw [hcellsb]
      exact (hr6 b cellb hcellsb).2.2.1
    have hlabel : joinLabel (joinLabel (cellLabel u.ref ⟨b, g, true⟩)
        (((u.ctl 0).atJoin (M.code txt)).lab 4))
        (joinLabel (((u.ctl 0).atJoin (M.code txt)).capLab 1)
          ((u.ctl 0).atJoin (M.code txt)).ctlLab) = 0 := by
      have h2 : ((u.ctl 0).atJoin (M.code txt)).lab 4 = 0 := by
        rw [hlabAJ 4]; exact hlab 4
      have h3 : ((u.ctl 0).atJoin (M.code txt)).capLab 1 = 0 := hcapLab 1
      simp only [hcellLabel, h2, h3, hctlLabAJ, joinLabel_zero_zero]
    have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 3 7 0).next) 0).pc =
        base + 6 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 6
      rw [haj.1, hpc]
    simp only [hcapAJ1, haddr, hwordb, hlabel]
    set d := h.dur (.load 3 1 4 .sc 0 1) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.load 3 1 4 .sc 0 1)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.load 3 1 4 .sc 0 1)
      (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 3 7 0).next (.load 3 1 4 .sc 0 1)) with hw
    refine ⟨⟨memRefInv_tick (memRefInv_loadStep (g := g) (d := d) (v := 7) (rf := readsFrom u.ref b) (L 
      := 0) hrefFull (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0:Nat) < 512 by omega)) hb512)
        (by omega) rfl) 0 _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, d, cell, w, ?_, hpc, hcap1⟩))))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc'))))))
    · intro c hc
      simp only [upd, hc, ↓reduceIte]
      exact hpcOther c hc
    · exact memCtlInv_set_next_zero hctlAJ (Or.inl (by omega)) (by omega)
        (Or.inr (Or.inr (Or.inl rfl)))
    · intro hbad
      have hcontra : base + 6 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 3 (7 % 2 ^ 64) 0 = 512
      rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3), hregAJ 0]
      exact hreg0 (by omega)
    · intro hbad
      rcases hbad with hbad | hbad | hbad
      · have hcontra : base + 6 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 6 = base + 1 := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 6 = base + 2 := hpc'.symm.trans hbad
        omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 3 (7 % 2 ^ 64) 2 = 7
      rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 3), hregAJ 2]
      exact hreg2b (by omega)
    · intro hle
      have hcontra : base + 6 ≤ base + 5 := hpc'.symm.le.trans hle
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 3 (7 % 2 ^ 64) 3 = 7
      rw [updAtSelf]
    · intro hle
      have hcontra : base + 7 ≤ base + 6 := hle.trans_eq hpc'
      omega
    · intro hbad
      rcases hbad with hbad | hbad
      · have hcontra : base + 6 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 6 = base + 1 := hpc'.symm.trans hbad
        omega
    · intro _
      refine ⟨b, g, hcapAJ1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
        ?_, ?_⟩
      · intro hle
        have hcontra : base + 6 ≤ base + 4 := by rw [← hpc']; exact hle
        omega
      · intro _
        exact hwordb
    · simp only [visibleTo, Order.atomic, Bool.true_or, authMsg, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, d, cell, w,
        by simp only [visibleTo, Order.atomic, Bool.true_or, authMsg, Instr.readsArrival],
        hpc, hcap1⟩)))))
  · -- arith at base + 6
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hcapAJ1 : ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩ := by
      rw [haj.2.2.2.2.1 1]
      exact hcap1
    have hreg3AJ : ((u.ctl 0).atJoin (M.code txt)).reg 3 = 7 := by
      rw [hregAJ 3]
      exact hreg3b hpc
    have hreg2AJ : ((u.ctl 0).atJoin (M.code txt)).reg 2 = 7 := by
      rw [hregAJ 2]
      exact hreg2b (by omega)
    have hlabel : joinLabel (joinLabel (((u.ctl 0).atJoin (M.code txt)).lab 3)
        (((u.ctl 0).atJoin (M.code txt)).lab 2))
        ((u.ctl 0).atJoin (M.code txt)).ctlLab = 0 := by
      have h1 : ((u.ctl 0).atJoin (M.code txt)).lab 3 = 0 := by
        rw [hlabAJ 3]; exact hlab 3
      have h2 : ((u.ctl 0).atJoin (M.code txt)).lab 2 = 0 := by
        rw [hlabAJ 2]; exact hlab 2
      simp only [h1, h2, hctlLabAJ, joinLabel_zero_zero]
    have hpc' : ((upd u.ctl 0 (((u.ctl 0).atJoin (M.code txt)).set 3 (7 + 7) 0).next) 0).pc =
        base + 7 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 7
      rw [haj.1, hpc]
    simp only [hreg3AJ, hreg2AJ, hlabel, ArithOp.eval]
    set d := h.dur (.arith .add 3 3 2) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.arith .add 3 3 2)) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.arith .add 3 3 2)
      (touchOf (u.ctl 0) (((u.ctl 0).atJoin (M.code txt)).set 3 (7 + 7) 0).next (.arith .add 3 3 2)) with hw
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w, ?_,
      hpc⟩)))))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc')))))))
    · intro c hc
      simp only [upd, hc, ↓reduceIte]
      exact hpcOther c hc
    · exact memCtlInv_set_next_zero hctlAJ (Or.inl (by omega)) (by omega)
        (Or.inr (Or.inr (Or.inl rfl)))
    · intro hbad
      have hcontra : base + 7 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 3 (7 + 7) 0 = 512
      rw [updAtOther _ _ (by omega : (0 : Nat) ≠ 3), hregAJ 0]
      exact hreg0 (by omega)
    · intro hbad
      rw [hpc'] at hbad
      rcases hbad with hbad | hbad | hbad <;> omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 3 (7 + 7) 2 = 7
      rw [updAtOther _ _ (by omega : (2 : Nat) ≠ 3), hregAJ 2]
      exact hreg2b (by omega)
    · intro hle
      rw [hpc'] at hle
      omega
    · intro hbad
      rw [hpc'] at hbad
      omega
    · intro _
      show upd ((u.ctl 0).atJoin (M.code txt)).reg 3 (7 + 7) 3 = 14
      rw [updAtSelf]
    · intro hbad
      rcases hbad with hbad | hbad
      · have hcontra : base + 7 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 7 = base + 1 := hpc'.symm.trans hbad
        omega
    · intro _
      refine ⟨b, g, hcapAJ1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
        ?_, ?_⟩
      · intro hle
        rw [hpc'] at hle
        omega
      · intro _
        exact hword7 (by omega)
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩))))))
  · -- send at base + 7
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hcapAJ1 : ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩ := by
      rw [haj.2.2.2.2.1 1]
      exact hcap1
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
    have hpc' : ((upd u.ctl 0 ((u.ctl 0).atJoin (M.code txt)).next) 0).pc = base + 8 := by
      show ((u.ctl 0).atJoin (M.code txt)).pc + 1 = base + 8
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
      (fun hbad => by have hcontra : base + 8 = base := hpc'.symm.trans hbad; omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
      ?_, hpc⟩))))))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpc'))))))))
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
      exact hreg0AJ
    · intro hbad
      rw [hpc'] at hbad
      rcases hbad with hbad | hbad | hbad <;> omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 7
      rw [hregAJ 2]
      exact hreg2b (by omega)
    · intro hle
      rw [hpc'] at hle
      omega
    · intro hbad
      rw [hpc'] at hbad
      omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 14
      rw [hregAJ 3]
      exact hreg3c (by omega)
    · intro hbad
      rcases hbad with hbad | hbad
      · have hcontra : base + 8 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 8 = base + 1 := hpc'.symm.trans hbad
        omega
    · intro _
      refine ⟨b, g, hcapAJ1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
        ?_, ?_⟩
      · intro hle
        rw [hpc'] at hle
        omega
      · intro _
        exact hword7 (by omega)
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩)))))))
  · -- jump at base + 8
    cases hexec
    have hcorr := hcell (by omega)
    obtain ⟨b, g, hcap1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
      hword0, hword7⟩ := hcorr
    have hcapAJ1 : ((u.ctl 0).atJoin (M.code txt)).cap 1 = ⟨b, g, true⟩ := by
      rw [haj.2.2.2.2.1 1]
      exact hcap1
    have hpc' : ((upd u.ctl 0 { ((u.ctl 0).atJoin (M.code txt)) with pc := base + 7 }) 0).pc =
        base + 7 := rfl
    set d := h.dur (.jump (base + 7)) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump (base + 7))) with hd
    set cell := h.timingCell (u.ref.dom 0) with hcell
    set w := h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump (base + 7))
      (touchOf (u.ctl 0) { ((u.ctl 0).atJoin (M.code txt)) with pc := base + 7 } (.jump (base + 7))) with hw
    refine ⟨⟨memRefInv_tick hrefFull 0 _ false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,
      cell, w, ?_, hpc⟩)))))))), ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc')))))))
    · intro c hc
      simp only [upd, hc, ↓reduceIte]
      exact hpcOther c hc
    · exact hctlAJ
    · intro hbad
      have hcontra : base + 7 = base := hpc'.symm.trans hbad
      omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 0 = 512
      rw [hregAJ 0]
      exact hreg0 (by omega)
    · intro hbad
      rw [hpc'] at hbad
      rcases hbad with hbad | hbad | hbad <;> omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 2 = 7
      rw [hregAJ 2]
      exact hreg2b (by omega)
    · intro hle
      rw [hpc'] at hle
      omega
    · intro hbad
      rw [hpc'] at hbad
      omega
    · intro _
      show ((u.ctl 0).atJoin (M.code txt)).reg 3 = 14
      rw [hregAJ 3]
      exact hreg3c (by omega)
    · intro hbad
      rcases hbad with hbad | hbad
      · have hcontra : base + 7 = base := hpc'.symm.trans hbad
        omega
      · have hcontra : base + 7 = base + 1 := hpc'.symm.trans hbad
        omega
    · intro _
      refine ⟨b, g, hcapAJ1, ⟨cellb, hcellsb, hstateb, hgenb, hsizeb⟩, hheld, hb512,
        ?_, ?_⟩
      · intro hle
        rw [hpc'] at hle
        omega
      · intro _
        exact hword7 (by omega)
    · simp only [visibleTo, Instr.readsArrival]
    · apply allowed_emit_mem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, cell, w,
        by simp only [visibleTo, Instr.readsArrival], hpc⟩))))))))

end Gabbro.Core.Goal.M1.Inout
