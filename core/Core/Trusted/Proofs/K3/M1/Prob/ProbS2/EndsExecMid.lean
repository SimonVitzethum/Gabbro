module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsHist
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.EndsExecBound

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The execution case at addresses `3` to `8` of `p_ends` (saving the answer, the branch, and
  the exit call number): one executed template instruction preserves the answer components
  (the none/rip correspondence, the drawn value in `rax`/`r12`, the long-loop answer) and the
  step bound off the loop.
-/

/-- One executed instruction of `p_ends` in the address band of this file, under
    the band hypothesis `hband`. -/
theorem endsHistInv_exec_mid {M : CodeModel} {hw : S.SHw} {st : Nat} {m m' : S.Bytes}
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
    (hband : t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8) :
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
  rcases hband with h | h | h | h | h | h
  · have hi : i = .movRR .r12 .rax := by
      have hc : (M.simage p_ends).code t.rip = some (.movRR .r12 .rax) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .r12 (t.reg .rax)).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .r12 (t.reg .rax)).next).reg q =
        (if q = .r12 then S.word (t.reg .rax) else t.reg q) := fun q => rfl
    have hb' : ((t.set .r12 (t.reg .rax)).next).blocked = false := hblockedf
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
    · intro v hv _ _
      rw [hreg .rax, if_neg (fun hh => by cases hh)]
      exact harax v (ha.symm.trans hv) (by omega) (by omega)
    · intro v hv _
      rw [hreg .r12, if_pos rfl]
      have hraxv := harax v (ha.symm.trans hv) (by omega) (by omega)
      rw [hraxv]
      exact Nat.mod_eq_of_lt (show v < 2 ^ 64 by
        rw [← hraxv]
        exact hraxlt (by omega) (by omega))
    · intro hr1 _
      exfalso
      omega
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .movRI .rbx 1 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rbx 1) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rbx 1).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rbx 1).next).reg q =
        (if q = .rbx then S.word 1 else t.reg q) := fun q => rfl
    have hb' : ((t.set .rbx 1).next).blocked = false := hblockedf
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
    · intro v hv _ _
      rw [hreg .rax, if_neg (fun hh => by cases hh)]
      exact harax v (ha.symm.trans hv) (by omega) (by omega)
    · intro v hv _
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro hr1 _
      exfalso
      omega
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .cmp .rax .rbx := by
      have hc : (M.simage p_ends).code t.rip = some (.cmp .rax .rbx) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ({ t.next with flags := S.cmpFlags (t.reg .rax) (t.reg .rbx) } :
        S.Thread).rip = t.rip + 1 := rfl
    have hb' : ({ t.next with flags := S.cmpFlags (t.reg .rax) (t.reg .rbx) } :
        S.Thread).blocked = false := hblockedf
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
    · intro v hv _ _
      exact harax v (ha.symm.trans hv) (by omega) (by omega)
    · intro v hv _
      exact har12 v (ha.symm.trans hv) (by omega)
    · intro hr1 _
      exfalso
      omega
    · intro hane
      have hb_old := hsteps (fun hh => hane (ha.trans hh))
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      rw [hb']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsnew, hrip'']
      exact ends_steps_succ hb_old
  · have hi : i = .jcc .e 9 := by
      have hc : (M.simage p_ends).code t.rip = some (.jcc .e 9) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec with
    | jccTaken _ _ hcc =>
        have hz : decide (S.word (t.reg .rax) = S.word (t.reg .rbx)) = true := by
          have hf6 := hflags6 h
          rw [hf6] at hcc
          exact hcc
        have hrax1 : t.reg .rax = 1 := by
          have hw1 : S.word (t.reg .rax) = 1 := by
            have h1 := decide_eq_true_eq.mp hz
            rw [hrbx (by omega)] at h1
            exact h1
          have hword : S.word (t.reg .rax) = t.reg .rax :=
            Nat.mod_eq_of_lt (hraxlt (by omega) (by omega))
          omega
        have ha1 : anew = some 1 := by
          rw [ha]
          cases haold : aold with
          | none =>
              exfalso
              have h2 := haiff.mp haold
              omega
          | some v =>
              have hraxv := harax v haold (by omega) (by omega)
              have hv1 : v = 1 := by omega
              subst hv1
              exact rfl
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
        · intro _ _
          exact ha1
        · intro hane
          exact absurd ha1 hane
    | jccNext _ _ hcc =>
        have hrip'' : (t.next).rip = t.rip + 1 := rfl
        have hb' : (t.next).blocked = false := hblockedf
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
        · intro v hv _ _
          exact harax v (ha.symm.trans hv) (by omega) (by omega)
        · intro v hv _
          exact har12 v (ha.symm.trans hv) (by omega)
        · intro hr1 _
          exfalso
          omega
        · intro hane
          have hb_old := hsteps (fun hh => hane (ha.trans hh))
          rw [hblockedf] at hb_old
          simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
          rw [hb']
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hsnew, hrip'']
          exact ends_steps_succ hb_old
  · have hi : i = .movRI .rax 4 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rax 4) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rax 4).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rax 4).next).reg q =
        (if q = .rax then S.word 4 else t.reg q) := fun q => rfl
    have hb' : ((t.set .rax 4).next).blocked = false := hblockedf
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
    · intro hr1 _
      exfalso
      omega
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
end Gabbro.Core.Goal.M1
