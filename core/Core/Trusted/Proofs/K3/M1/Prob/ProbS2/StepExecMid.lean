module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Ends

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reachable-state invariant of `p_ends` on S (assignment K3-W9) for an
  executed instruction at addresses `3` to `8`, by the instruction cases of `endsTemplate`.
-/

theorem endsInv_step_exec_mid {M : CodeModel} {os : S.Os} {hw : S.SHw}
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
    (hband : t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8) :
    t''.entry = 0 ∧ t''.buf = [] ∧ t''.rip ≤ 16 ∧
    (t''.blocked = true → t''.rip = 2) ∧ (t''.done = true → t''.rip = 9) ∧
    (1 ≤ t''.rip → t''.reg .rdi = 0) ∧ (t''.rip = 2 → t''.reg .rax = 0) ∧
    (t''.rip = 8 → t''.reg .rax = 4) ∧ (t''.rip = 15 → t''.reg .rax = 1) ∧
    (4 ≤ t''.rip → t''.rip ≤ 7 → t''.reg .r12 = t''.reg .rax) ∧
    (3 ≤ t''.rip → t''.rip ≤ 7 → t''.reg .rax < 2 ^ 64) ∧
    (5 ≤ t''.rip → t''.reg .rbx = 1) ∧
    (t''.rip = 6 → t''.flags = S.cmpFlags (t''.reg .rax) (t''.reg .rbx)) ∧
    (9 ≤ t''.rip → t''.done = false → t''.reg .r12 = 1) := by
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
    · intro _ _
      rw [hreg .r12, hreg .rax, if_pos rfl, if_neg (fun hh => by cases hh)]
      exact Nat.mod_eq_of_lt (hraxlt (by omega) (by omega))
    · intro _ _
      rw [hreg .rax, if_neg (fun hh => by cases hh)]
      exact hraxlt (by omega) (by omega)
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
    · intro _ _
      rw [hreg .r12, hreg .rax, if_neg (fun hh => by cases hh),
        if_neg (fun hh => by cases hh)]
      exact hr12 (by omega) (by omega)
    · intro _ _
      rw [hreg .rax, if_neg (fun hh => by cases hh)]
      exact hraxlt (by omega) (by omega)
    · intro _
      rw [hreg, if_pos rfl]
      exact word_one
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro hr _
      exfalso
      rw [hrip'', h] at hr
      omega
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
    · intro _ _
      exact hr12 (by omega) (by omega)
    · intro _ _
      exact hraxlt (by omega) (by omega)
    · intro _
      exact hrbx (by omega)
    · intro _
      rfl
    · intro hr _
      exfalso
      rw [hrip'', h] at hr
      omega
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
        have hrip9 : ({ t with rip := 9 } : S.Thread).rip = 9 := rfl
        refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrip9]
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
        · intro _ _
          rw [hr12 (by omega) (by omega)]
          exact hrax1
    | jccNext _ _ hcc =>
        have hrip7 : (t.next).rip = t.rip + 1 := rfl
        refine ⟨hentry, hbuf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrip7, h]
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
          exact hrdi (by omega)
        · intro hr
          exfalso
          rw [hrip7, h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip7, h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip7, h] at hr
          omega
        · intro _ _
          exact hr12 (by omega) (by omega)
        · intro _ _
          exact hraxlt (by omega) (by omega)
        · intro _
          exact hrbx (by omega)
        · intro hr
          exfalso
          rw [hrip7, h] at hr
          omega
        · intro hr _
          exfalso
          rw [hrip7, h] at hr
          omega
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
      rw [hreg .rdi, if_neg (fun hh => by cases hh)]
      exact hrdi (by omega)
    · intro hr
      exfalso
      rw [hrip'', h] at hr
      omega
    · intro _
      rw [hreg, if_pos rfl]
      exact Nat.mod_eq_of_lt (lt_two_pow64 4 (by omega))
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
