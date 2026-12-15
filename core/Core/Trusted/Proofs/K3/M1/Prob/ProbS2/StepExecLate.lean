module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Ends

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reachable-state invariant of `p_ends` on S (assignment K3-W9) for an
  executed instruction at addresses `9` to `16`, by the instruction cases of `endsTemplate`.
-/

theorem endsInv_step_exec_late {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {t t'' : S.Thread} {i : S.SInstr} {st : Nat} {m m' : S.Bytes}
    (hcodei : (M.simage p_ends).code t.rip = some i) (hexec : S.Exec hw st m t i t'' m')
    (hentry : t.entry = 0) (hbuf : t.buf = []) (hblocked : t.blocked = true → t.rip = 2)
    (hdone : t.done = true → t.rip = 9) (hrdi : 1 ≤ t.rip → t.reg .rdi = 0)
    (hrax2 : t.rip = 2 → t.reg .rax = 0) (hrax8 : t.rip = 8 → t.reg .rax = 4)
    (hrax15 : t.rip = 15 → t.reg .rax = 1)
    (hr12 : 4 ≤ t.rip → t.rip ≤ 7 → t.reg .r12 = t.reg .rax)
    (hraxlt : 3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax < 2 ^ 64)
    (hrbx : 5 ≤ t.rip → t.reg .rbx = 1)
    (hflags6 : t.rip = 6 → t.flags = S.cmpFlags (t.reg .rax) (t.reg .rbx))
    (hloop : 9 ≤ t.rip → t.done = false → t.reg .r12 = 1)
    (hdonex0 : t.done = false)
    (hband : t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨
      t.rip = 15 ∨ t.rip = 16) :
    t''.entry = 0 ∧ t''.buf = [] ∧ t''.rip ≤ 16 ∧
    (t''.blocked = true → t''.rip = 2) ∧ (t''.done = true → t''.rip = 9) ∧
    (1 ≤ t''.rip → t''.reg .rdi = 0) ∧ (t''.rip = 2 → t''.reg .rax = 0) ∧
    (t''.rip = 8 → t''.reg .rax = 4) ∧ (t''.rip = 15 → t''.reg .rax = 1) ∧
    (4 ≤ t''.rip → t''.rip ≤ 7 → t''.reg .r12 = t''.reg .rax) ∧
    (3 ≤ t''.rip → t''.rip ≤ 7 → t''.reg .rax < 2 ^ 64) ∧
    (5 ≤ t''.rip → t''.reg .rbx = 1) ∧
    (t''.rip = 6 → t''.flags = S.cmpFlags (t''.reg .rax) (t''.reg .rbx)) ∧
    (9 ≤ t''.rip → t''.done = false → t''.reg .r12 = 1) := by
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro hd
      have hdtrue : t.done = true := hd
      have hdonex' : t.done = false := hdonex0
      rw [hdtrue] at hdonex'
      cases hdonex'
    · intro _
      rw [hreg, if_pos rfl]
      exact word_zero
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _
      rw [hreg .rbx, if_neg (fun hh => by cases hh)]
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hd'
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact hloop (by omega) hd'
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro hd
      have hdtrue : t.done = true := hd
      have hdonex' : t.done = false := hdonex0
      rw [hdtrue] at hdonex'
      cases hdonex'
    · intro _
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _
      rw [hreg .rbx, if_neg (fun hh => by cases hh)]
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hd'
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact hloop (by omega) hd'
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro hd
      have hdtrue : t.done = true := hd
      have hdonex' : t.done = false := hdonex0
      rw [hdtrue] at hdonex'
      cases hdonex'
    · intro _
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _
      rw [hreg .rbx, if_neg (fun hh => by cases hh)]
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hd'
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact hloop (by omega) hd'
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro hd
      have hdtrue : t.done = true := hd
      have hdonex' : t.done = false := hdonex0
      rw [hdtrue] at hdonex'
      cases hdonex'
    · intro _
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _
      rw [hreg .rbx, if_neg (fun hh => by cases hh)]
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hd'
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact hloop (by omega) hd'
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro hd
      have hdtrue : t.done = true := hd
      have hdonex' : t.done = false := hdonex0
      rw [hdtrue] at hdonex'
      cases hdonex'
    · intro _
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _
      rw [hreg .rbx, if_neg (fun hh => by cases hh)]
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hd'
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact hloop (by omega) hd'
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro hd
      have hdtrue : t.done = true := hd
      have hdonex' : t.done = false := hdonex0
      rw [hdtrue] at hdonex'
      cases hdonex'
    · intro _
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _
      rw [hreg, if_pos rfl]
      exact word_one
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip'', h] at hr2
      omega
    · intro _
      rw [hreg .rbx, if_neg (fun hh => by cases hh)]
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _ hd'
      rw [hreg .r12, if_neg (fun hh => by cases hh)]
      exact hloop (by omega) hd'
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
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip9]
      omega
    · intro hb
      exfalso
      have h2 := hblocked hb
      omega
    · intro _
      rw [hrip9]
    · intro _
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip9] at hr
      omega
    · intro hr
      exfalso
      rw [hrip9] at hr
      omega
    · intro hr
      exfalso
      rw [hrip9] at hr
      omega
    · intro _ hr2
      exfalso
      rw [hrip9] at hr2
      omega
    · intro _ hr2
      exfalso
      rw [hrip9] at hr2
      omega
    · intro _
      exact hrbx (by omega)
    · intro hr
      exfalso
      rw [hrip9] at hr
      omega
    · intro _ hd'
      exact hloop (by omega) hd'
end Gabbro.Core.Goal.M1
