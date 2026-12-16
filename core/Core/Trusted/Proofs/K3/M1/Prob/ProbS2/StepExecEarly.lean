module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Ends

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reachable-state invariant of `p_ends` on S (assignment K3-W9) for an
  executed instruction at addresses `0` to `2`, by the instruction cases of `endsTemplate`.
-/

theorem endsInv_step_exec_early {M : CodeModel} {os : S.Os} {hw : S.SHw}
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
    (hband : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2) :
    t''.entry = 0 ∧ t''.buf = [] ∧ t''.rip ≤ 16 ∧
    (t''.blocked = true → t''.rip = 2) ∧ (t''.done = true → t''.rip = 9) ∧
    (1 ≤ t''.rip → t''.reg .rdi = 0) ∧ (t''.rip = 2 → t''.reg .rax = 0) ∧
    (t''.rip = 8 → t''.reg .rax = 4) ∧ (t''.rip = 15 → t''.reg .rax = 1) ∧
    (4 ≤ t''.rip → t''.rip ≤ 7 → t''.reg .r12 = t''.reg .rax) ∧
    (3 ≤ t''.rip → t''.rip ≤ 7 → t''.reg .rax < 2 ^ 64) ∧
    (5 ≤ t''.rip → t''.reg .rbx = 1) ∧
    (t''.rip = 6 → t''.flags = S.cmpFlags (t''.reg .rax) (t''.reg .rbx)) ∧
    (9 ≤ t''.rip → t''.done = false → t''.reg .r12 = 1) := by
  rcases hband with h | h | h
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
      exfalso
      have h9 := hdone hd
      omega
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
    · intro hr _
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr _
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
    · intro hr _
      exfalso
      rw [hrip'', h] at hr
      omega
  · have hi : i = .movRI .rax 0 := by
      have hc : (M.simage p_ends).code t.rip = some (.movRI .rax 0) := by
        rw [ends_code_table hf ht, h]
        rfl
      rw [hc] at hcodei
      simp only [Option.some.injEq] at hcodei
      exact hcodei.symm
    subst hi
    cases hexec
    have hrip'' : ((t.set .rax 0).next).rip = t.rip + 1 := rfl
    have hreg : ∀ q, ((t.set .rax 0).next).reg q =
        (if q = .rax then S.word 0 else t.reg q) := fun q => rfl
    refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip'', h]
      omega
    · intro _
      rw [hrip'', h]
    · intro hd
      exfalso
      have h9 := hdone hd
      omega
    · intro _
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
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
    · intro hr _
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr _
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
    · intro hr _
      exfalso
      rw [hrip'', h] at hr
      omega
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
