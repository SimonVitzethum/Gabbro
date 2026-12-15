module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsHist
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.EndsExecBound

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The execution case at addresses `9` to `16` of `p_ends` (the long sending loop): one executed
  template instruction preserves the answer components (the none/rip correspondence, the drawn
  value in `rax`/`r12`, the long-loop answer) and the step bound off the loop.
-/

/-- One executed instruction of `p_ends` in the address band of this file, under
    the band hypothesis `hband`. -/
theorem endsHistInv_exec_late {M : CodeModel} {hw : S.SHw} {st : Nat} {m m' : S.Bytes}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {t t' : S.Thread} {i : S.SInstr} {aold anew : Option Nat} {sold snew : Nat}
    (hcodei : (M.simage p_ends).code t.rip = some i)
    (hexec : S.Exec hw st m t i t' m')
    (hinv_t : t.entry = 0 ∧ t.buf = [] ∧ t.rip ≤ 16 ∧
      (t.blocked = true → t.rip = 2) ∧ (t.done = true → t.rip = 9) ∧
      (1 ≤ t.rip → t.reg .rdi = 0) ∧ (t.rip = 2 → t.reg .rax = 0) ∧
      (t.rip = 8 → t.reg .rax = 4) ∧ (t.rip = 15 → t.reg .rax = 1) ∧
      (4 ≤ t.rip → t.rip ≤ 7 → t.reg .r12 = t.reg .rax) ∧
      (3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax < 2 ^ 64) ∧
      (5 ≤ t.rip → t.reg .rbx = 1) ∧
      (t.rip = 6 → t.flags = S.cmpFlags (t.reg .rax) (t.reg .rbx)) ∧
      (9 ≤ t.rip → t.done = false → t.reg .r12 = 1))
    (hcomp_t : (aold = none ↔ t.rip ≤ 2) ∧
      (∀ v, aold = some v → v = 0 ∨ v = 1) ∧
      (∀ v, aold = some v → 3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax = v) ∧
      (∀ v, aold = some v → 4 ≤ t.rip → t.reg .r12 = v) ∧
      (9 ≤ t.rip → t.done = false → aold = some 1) ∧
      (aold ≠ some 1 → sold ≤ 2 * t.rip + 4 + (if t.blocked then 2 else 1)))
    (ha : anew = aold) (hsnew : snew = sold + 1)
    (hdone : t.done = false) (hblockedf : t.blocked = false)
    (hband : t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨
      t.rip = 15 ∨ t.rip = 16) :
    (anew = none ↔ t'.rip ≤ 2) ∧
    (∀ v, anew = some v → v = 0 ∨ v = 1) ∧
    (∀ v, anew = some v → 3 ≤ t'.rip → t'.rip ≤ 7 → t'.reg .rax = v) ∧
    (∀ v, anew = some v → 4 ≤ t'.rip → t'.reg .r12 = v) ∧
    (9 ≤ t'.rip → t'.done = false → anew = some 1) ∧
    (anew ≠ some 1 → snew ≤ 2 * t'.rip + 4 + (if t'.blocked then 2 else 1)) := by
  obtain ⟨hentry, hbuf, hrip16, hblocked, hdonei, hrdi, hrax2, hrax8, hrax15, hr12i,
    hraxlt, hrbx, hflags6, hloopi⟩ := hinv_t
  obtain ⟨haiff, hav, harax, har12, haloop, hsteps⟩ := hcomp_t
  have hbound_old : ∀ {v : Nat}, aold = some v → v ≠ 1 →
      sold ≤ 2 * t.rip + 4 + (if t.blocked then 2 else 1) := by
    intro v hv hv1
    exact hsteps (by rw [hv]; simp only [Option.some.injEq, ne_eq]; exact hv1)
  rcases hband with h | h | h | h | h | h | h | h
  · have hi : i = .movRI .rdi 0 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rdi 0) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rdi 0).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rdi 0).next).reg q =
        (if q = .rdi then S.word 0 else t.reg q) := fun q => rfl
    have hb' : ((t.set .rdi 0).next).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .movRI .rsi 0 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rsi 0) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rsi 0).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rsi 0).next).reg q =
        (if q = .rsi then S.word 0 else t.reg q) := fun q => rfl
    have hb' : ((t.set .rsi 0).next).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .movRI .rdx 0 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rdx 0) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rdx 0).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rdx 0).next).reg q =
        (if q = .rdx then S.word 0 else t.reg q) := fun q => rfl
    have hb' : ((t.set .rdx 0).next).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .movRI .r10 0 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .r10 0) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .r10 0).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .r10 0).next).reg q =
        (if q = .r10 then S.word 0 else t.reg q) := fun q => rfl
    have hb' : ((t.set .r10 0).next).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .movRI .r8 0 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .r8 0) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .r8 0).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .r8 0).next).reg q =
        (if q = .r8 then S.word 0 else t.reg q) := fun q => rfl
    have hb' : ((t.set .r8 0).next).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .movRI .rax 1 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rax 1) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rax 1).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rax 1).next).reg q =
        (if q = .rax then S.word 1 else t.reg q) := fun q => rfl
    have hb' : ((t.set .rax 1).next).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .syscall := by
      have hc : (M.simage p_ends).code t.rip = some .syscall := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
  · have hi : i = .jmp 9 := by
      have hc : (M.simage p_ends).code t.rip = some (.jmp 9) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip9 : ({ t with rip := 9 } : S.Thread).rip = 9 := rfl
    have hb' : ({ t with rip := 9 } : S.Thread).blocked = false := hblockedf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        exfalso
        have h2 := haiff.mp (ha.symm.trans hnone)
        omega
      · intro hr1
        exfalso
        omega
    · intro v hv
      rw [ha] at hv
      exact hav v hv
    · intro v _ _ hr2
      exfalso
      omega
    · intro v hv _
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro _ hd'
      rw [ha]
      exact haloop (by omega) hd'
    · intro hane
      exact absurd (ha.trans (haloop (by omega) hdone)) hane
end Gabbro.Core.Goal.M1
