module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToHelpersB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The successor invariant after the allocation step of the B thread
  classification for `p_mem`: a successful `allocS` puts the new handle in
  register `1` and `1` in register `8`, a failed one leaves register `1`
  empty and puts `0` in register `8`; both advance past the allocation
  instruction and leave it owed. Extracted from `MemThreadEmitB.lean`.
-/

/-- Successor invariant after a successful `allocS` step of `p_mem`. -/
theorem thread_mem_emit_allocS_inv {M : CodeModel} {txt : String} {base : Nat}
    {x : Execution} {hw : Hw} {t : TCtl} {i dm w ba gen : Nat}
    (hup : ∀ j ev, j < i → x.event j = some ev → BEventFormMem base ev)
    (ht : MemBInv base t) (hpc : t.pc = base + 1)
    (hbound : ba + (t.atJoin (M.code txt).joinAt).reg 0 ≤ 2 ^ 64) :
    MemBInv base
            { (({ (t.atJoin (M.code txt).joinAt) with
                cap := fun r => if r = 1 then ⟨ba, gen, true⟩
                  else (t.atJoin (M.code txt).joinAt).cap r,
                capLab := fun r => if r = 1 then
                  joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
                  else (t.atJoin (M.code txt).joinAt).capLab r,
                pc := (t.atJoin (M.code txt).joinAt).pc + 1 }).put 8 1
              (joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i))) with
              owed := some ⟨.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false,
                t.view (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false),
                t.touchOf ((({ (t.atJoin (M.code txt).joinAt) with
                  cap := fun r => if r = 1 then ⟨ba, gen, true⟩
                    else (t.atJoin (M.code txt).joinAt).cap r,
                  capLab := fun r => if r = 1 then
                    joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                      ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
                    else (t.atJoin (M.code txt).joinAt).capLab r,
                  pc := (t.atJoin (M.code txt).joinAt).pc + 1 }).put 8 1
                (joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i))))
                  (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false),
                hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : ∀ e ∈ (t.atJoin (M.code txt).joinAt).ctl, e.1 = 0 :=
    fun e he => hctl e (List.mem_filter.mp he).1
  have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 :=
    bCtlLab_eq_zero hctlA
  have hshape : x.shapeAt i = 0 := shapeAt_eq_zero_mem hup
  have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
  have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0 (by intro h; cases h)
  have hbound512 : ba + 512 ≤ 2 ^ 64 := by
    have hb2 : ba + (t.atJoin (M.code txt).joinAt).reg 0 ≤ 2 ^ 64 := hbound
    rwa [hreg0A] at hb2
  refine ⟨?_, ?_, ?_, hmsgLab, hmsg, hctlA, ?_,
    Or.inr ⟨_, rfl, Or.inr (Or.inl ⟨rfl, by
      show t.pc + 1 = base + 2
      omega⟩)⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
  · intro r hr
    show (if r = 8 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
        ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
      else (t.atJoin (M.code txt).joinAt).lab r) = 0
    by_cases hr8 : r = 8
    · subst hr8
      rw [if_pos rfl]
      simp only [hlabA0, hctlLabA, hshape, joinLabel_zero_zero]
    · rw [if_neg hr8]
      exact hlab r hr
  · intro r
    show (if r = 8 then false else (t.atJoin (M.code txt).joinAt).rel r) = false
    by_cases hr8 : r = 8
    · subst hr8
      rw [if_pos rfl]
    · rw [if_neg hr8]
      exact hrel r
  · intro r
    show (if r = 1 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
        ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
      else (t.atJoin (M.code txt).joinAt).capLab r) = 0
    by_cases hr1 : r = 1
    · subst hr1
      rw [if_pos rfl]
      simp only [hlabA0, hctlLabA, hshape, joinLabel_zero_zero]
    · rw [if_neg hr1]
      exact hcapLab r
  · intro r hr
    show (if r = 1 then ⟨ba, gen, true⟩
      else (t.atJoin (M.code txt).joinAt).cap r) = noHandle
    rw [if_neg hr]
    exact hcap r hr
  · intro hbad
    exfalso
    have h1 : t.pc + 1 = base := hbad
    rw [hpc] at h1
    omega
  · intro _
    exact hreg0A
  · intro _
    exact hreg2le (Or.inr (Or.inl hpc))
  · intro hle
    obtain ⟨hle1, -⟩ := hle
    have h1 : base + 5 ≤ t.pc + 1 := hle1
    omega
  · intro _
    exact hreg3le (by omega)
  · intro _
    refine Or.inl ⟨ba, gen, ?_, ?_, hbound512⟩
    · show (if 1 = 1 then ⟨ba, gen, true⟩
        else (t.atJoin (M.code txt).joinAt).cap 1) = ⟨ba, gen, true⟩
      rw [if_pos rfl]
    · show (if 8 = 8 then (1 : Nat) % 2 ^ 64
        else (t.atJoin (M.code txt).joinAt).reg 8) = 1
      rw [if_pos rfl]
      exact Nat.mod_eq_of_lt (by omega)
  · intro hbad
    exfalso
    rcases hbad with hbad | hbad | hbad
    · have h1 : t.pc + 1 = base + 8 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 9 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 10 := hbad
      rw [hpc] at h1
      omega

/-- Successor invariant after a failed `allocS` step of `p_mem`. -/
theorem thread_mem_emit_allocSFail_inv {M : CodeModel} {txt : String} {base : Nat}
    {x : Execution} {hw : Hw} {t : TCtl} {i dm w : Nat}
    (hup : ∀ j ev, j < i → x.event j = some ev → BEventFormMem base ev)
    (ht : MemBInv base t) (hpc : t.pc = base + 1) :
    MemBInv base
            { (({ (t.atJoin (M.code txt).joinAt) with
                cap := fun r => if r = 1 then noHandle
                  else (t.atJoin (M.code txt).joinAt).cap r,
                capLab := fun r => if r = 1 then
                  joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
                  else (t.atJoin (M.code txt).joinAt).capLab r,
                pc := (t.atJoin (M.code txt).joinAt).pc + 1 }).put 8 0
              (joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i))) with
              owed := some ⟨.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false,
                t.view (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false),
                t.touchOf ((({ (t.atJoin (M.code txt).joinAt) with
                  cap := fun r => if r = 1 then noHandle
                    else (t.atJoin (M.code txt).joinAt).cap r,
                  capLab := fun r => if r = 1 then
                    joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                      ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
                    else (t.atJoin (M.code txt).joinAt).capLab r,
                  pc := (t.atJoin (M.code txt).joinAt).pc + 1 }).put 8 0
                (joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i))))
                  (.allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false),
                hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : ∀ e ∈ (t.atJoin (M.code txt).joinAt).ctl, e.1 = 0 :=
    fun e he => hctl e (List.mem_filter.mp he).1
  have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 :=
    bCtlLab_eq_zero hctlA
  have hshape : x.shapeAt i = 0 := shapeAt_eq_zero_mem hup
  have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
  have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0 (by intro h; cases h)
  refine ⟨?_, ?_, ?_, hmsgLab, hmsg, hctlA, ?_,
    Or.inr ⟨_, rfl, Or.inr (Or.inl ⟨rfl, by
      show t.pc + 1 = base + 2
      omega⟩)⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
  · intro r hr
    show (if r = 8 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
        ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
      else (t.atJoin (M.code txt).joinAt).lab r) = 0
    by_cases hr8 : r = 8
    · subst hr8
      rw [if_pos rfl]
      simp only [hlabA0, hctlLabA, hshape, joinLabel_zero_zero]
    · rw [if_neg hr8]
      exact hlab r hr
  · intro r
    show (if r = 8 then false else (t.atJoin (M.code txt).joinAt).rel r) = false
    by_cases hr8 : r = 8
    · subst hr8
      rw [if_pos rfl]
    · rw [if_neg hr8]
      exact hrel r
  · intro r
    show (if r = 1 then joinLabel (joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
        ((t.atJoin (M.code txt).joinAt).ctlLab)) (x.shapeAt i)
      else (t.atJoin (M.code txt).joinAt).capLab r) = 0
    by_cases hr1 : r = 1
    · subst hr1
      rw [if_pos rfl]
      simp only [hlabA0, hctlLabA, hshape, joinLabel_zero_zero]
    · rw [if_neg hr1]
      exact hcapLab r
  · intro r hr
    show (if r = 1 then noHandle
      else (t.atJoin (M.code txt).joinAt).cap r) = noHandle
    rw [if_neg hr]
    exact hcap r hr
  · intro hbad
    exfalso
    have h1 : t.pc + 1 = base := hbad
    rw [hpc] at h1
    omega
  · intro _
    exact hreg0A
  · intro _
    exact hreg2le (Or.inr (Or.inl hpc))
  · intro hle
    obtain ⟨hle1, -⟩ := hle
    have h1 : base + 5 ≤ t.pc + 1 := hle1
    omega
  · intro _
    exact hreg3le (by omega)
  · intro _
    refine Or.inr ⟨?_, ?_, Or.inl ?_⟩
    · show (if 1 = 1 then noHandle
        else (t.atJoin (M.code txt).joinAt).cap 1) = noHandle
      rw [if_pos rfl]
    · show (if 8 = 8 then (0 : Nat) % 2 ^ 64
        else (t.atJoin (M.code txt).joinAt).reg 8) = 0
      rw [if_pos rfl]
      exact Nat.zero_mod _
    · show t.pc + 1 = base + 2
      omega
  · intro hbad
    exfalso
    rcases hbad with hbad | hbad | hbad
    · have h1 : t.pc + 1 = base + 8 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 9 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 10 := hbad
      rw [hpc] at h1
      omega

end Gabbro.Core.Goal.M1.Inout
