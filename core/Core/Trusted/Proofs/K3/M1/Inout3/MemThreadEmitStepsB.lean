module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToHelpersB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The successor invariants after the store, load and send steps of the B
  thread classification for `p_mem`, each leaving the executed instruction
  owed. Extracted from `MemThreadEmitB.lean`.
-/

/-- Successor invariant after the store step of `p_mem`. -/
theorem thread_mem_emit_store_inv {M : CodeModel} {txt : String} {base : Nat}
    {x : Execution} {hw : Hw} {t : TCtl} {dm w b g : Nat}
    (ht : MemBInv base t) (hpc : t.pc = base + 6)
    (hcap1 : t.cap 1 = ⟨b, g, true⟩) (hreg8eq1 : t.reg 8 = 1)
    (hbound : b + 512 ≤ 2 ^ 64) :
    MemBInv base
            { ((t.atJoin (M.code txt).joinAt).next) with
              owed := some ⟨.store 1 4 2 .sc 0 1 none, t.view (.store 1 4 2 .sc 0 1 none),
                t.touchOf ((t.atJoin (M.code txt).joinAt).next)
                  (.store 1 4 2 .sc 0 1 none), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : ∀ e ∈ (t.atJoin (M.code txt).joinAt).ctl, e.1 = 0 :=
    fun e he => hctl e (List.mem_filter.mp he).1
  have hreg2A : (t.atJoin (M.code txt).joinAt).reg 2 = 7 := hreg2ge ⟨by omega, by omega⟩
  refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctlA, hcap,
    Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
      show t.pc + 1 = base + 7
      omega⟩))))))⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
  · intro hbad
    exfalso
    have h1 : t.pc + 1 = base := hbad
    rw [hpc] at h1
    omega
  · intro _
    exact hreg0ge (by omega)
  · intro hbad
    exfalso
    rcases hbad with hbad | hbad | hbad | hbad
    · have h1 : t.pc + 1 = base := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 1 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 2 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 3 := hbad
      rw [hpc] at h1
      omega
  · intro _
    exact hreg2A
  · intro _
    exact hreg3le (by omega)
  · intro _
    exact Or.inl ⟨b, g, hcap1, hreg8eq1, hbound⟩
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

/-- Successor invariant after the load step of `p_mem`. -/
theorem thread_mem_emit_load_inv {M : CodeModel} {txt : String} {base : Nat}
    {x : Execution} {hw : Hw} {t : TCtl} {dm w v lb b g : Nat}
    (ht : MemBInv base t) (hpc : t.pc = base + 7)
    (hcap1 : t.cap 1 = ⟨b, g, true⟩) (hreg8eq1 : t.reg 8 = 1)
    (hbound : b + 512 ≤ 2 ^ 64) :
    MemBInv base
            { (((t.atJoin (M.code txt).joinAt).put 3 v
                (joinLabel (joinLabel lb ((t.atJoin (M.code txt).joinAt).lab 4))
                  (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)))).next) with
              owed := some ⟨.load 3 1 4 .sc 0 1, t.view (.load 3 1 4 .sc 0 1),
                t.touchOf (((t.atJoin (M.code txt).joinAt).put 3 v
                  (joinLabel (joinLabel lb ((t.atJoin (M.code txt).joinAt).lab 4))
                    (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                      ((t.atJoin (M.code txt).joinAt).ctlLab)))).next)
                  (.load 3 1 4 .sc 0 1), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : ∀ e ∈ (t.atJoin (M.code txt).joinAt).ctl, e.1 = 0 :=
    fun e he => hctl e (List.mem_filter.mp he).1
  have hcap1A : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b, g, true⟩ := hcap1
  refine ⟨?_, ?_, hcapLab, hmsgLab, hmsg, hctlA, hcap,
    Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
      show t.pc + 1 = base + 8
      omega⟩)))))))⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    show (if r = 3 then joinLabel (joinLabel lb
        ((t.atJoin (M.code txt).joinAt).lab 4))
        (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
          ((t.atJoin (M.code txt).joinAt).ctlLab))
      else (t.atJoin (M.code txt).joinAt).lab r) = 0
    rw [if_neg hr]
    exact hlab r hr
  · intro r
    show (if r = 3 then false
      else (t.atJoin (M.code txt).joinAt).rel r) = false
    by_cases hr3 : r = 3
    · subst hr3
      rw [if_pos rfl]
    · rw [if_neg hr3]
      exact hrel r
  · intro hbad
    exfalso
    have h1 : t.pc + 1 = base := hbad
    rw [hpc] at h1
    omega
  · intro _
    show (if 0 = 3 then v % 2 ^ 64
      else (t.atJoin (M.code txt).joinAt).reg 0) = 512
    rw [if_neg (by omega)]
    exact hreg0ge (by omega)
  · intro hbad
    exfalso
    rcases hbad with hbad | hbad | hbad | hbad
    · have h1 : t.pc + 1 = base := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 1 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 2 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 3 := hbad
      rw [hpc] at h1
      omega
  · intro _
    show (if 2 = 3 then v % 2 ^ 64
      else (t.atJoin (M.code txt).joinAt).reg 2) = 7
    rw [if_neg (by omega)]
    exact hreg2ge ⟨by omega, by omega⟩
  · intro hle
    exfalso
    have h1 : t.pc + 1 ≤ base + 7 := hle
    omega
  · show (if 4 = 3 then v % 2 ^ 64
      else (t.atJoin (M.code txt).joinAt).reg 4) = 0
    rw [if_neg (by omega)]
    exact hreg4
  · intro _
    refine Or.inl ⟨b, g, ?_, ?_, hbound⟩
    · exact hcap1A
    · show (if 8 = 3 then v % 2 ^ 64
        else (t.atJoin (M.code txt).joinAt).reg 8) = 1
      rw [if_neg (by omega)]
      exact hreg8eq1
  · intro _
    show (if 3 = 3 then v % 2 ^ 64
      else (t.atJoin (M.code txt).joinAt).reg 3) < 2 ^ 64
    rw [if_pos rfl]
    exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64)

/-- Successor invariant after the send step of `p_mem`. -/
theorem thread_mem_emit_send_inv {M : CodeModel} {txt : String} {base : Nat}
    {x : Execution} {hw : Hw} {t : TCtl} {dm w : Nat}
    (ht : MemBInv base t) (hpc : t.pc = base + 9) :
    MemBInv base
            { ((t.atJoin (M.code txt).joinAt).next) with
              owed := some ⟨.send 0 0 0 0 false none,
                t.view (.send 0 0 0 0 false none),
                t.touchOf ((t.atJoin (M.code txt).joinAt).next)
                  (.send 0 0 0 0 false none), hw.timingCell dm, w, false⟩ } := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
  have hctlA : ∀ e ∈ (t.atJoin (M.code txt).joinAt).ctl, e.1 = 0 :=
    fun e he => hctl e (List.mem_filter.mp he).1
  have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
  refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctlA, hcap,
    Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, by
        show t.pc + 1 = base + 10
        omega⟩))))))))⟩, ?_, ?_, ?_, ?_, ?_, hreg4, ?_, ?_⟩
  · intro hbad
    exfalso
    have h1 : t.pc + 1 = base := hbad
    rw [hpc] at h1
    omega
  · intro _
    exact hreg0A
  · intro hbad
    exfalso
    rcases hbad with hbad | hbad | hbad | hbad
    · have h1 : t.pc + 1 = base := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 1 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 2 := hbad
      rw [hpc] at h1
      omega
    · have h1 : t.pc + 1 = base + 3 := hbad
      rw [hpc] at h1
      omega
  · intro hle
    obtain ⟨-, hle2⟩ := hle
    have h1 : t.pc + 1 ≤ base + 8 := hle2
    omega
  · intro hle
    exfalso
    have h1 : t.pc + 1 ≤ base + 7 := hle
    omega
  · intro _
    rcases hcapge (by omega) with hs | hf
    · exact Or.inl hs
    · refine Or.inr ⟨hf.1, hf.2.1, Or.inr (Or.inr (Or.inr ?_))⟩
      show t.pc + 1 = base + 10
      omega
  · intro _
    exact hreg3lt (Or.inr (Or.inl (by omega)))

end Gabbro.Core.Goal.M1.Inout
