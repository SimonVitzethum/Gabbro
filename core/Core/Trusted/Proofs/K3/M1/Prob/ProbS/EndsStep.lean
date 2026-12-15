module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Ends

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reachable-state invariant of `p_ends` on S (assignment K3-W9), by the
  instruction cases of `endsTemplate` and the generic step classification.
-/

/-- One step of the image of `p_ends` from a state satisfying the invariant keeps it. -/
theorem endsInv_step {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos0 : S.OsOk (M.scontract p_ends) os) (hhw : M.hwOkS p_ends hw)
    {s s' : S.SState} {e : S.SEv} (hinv : endsInv s)
    (hstep : S.SStep (M.simage p_ends).code os hw s e s') : endsInv s' := by
  obtain ⟨honly, ⟨t, ht0⟩, hinvt⟩ := hinv
  obtain ⟨hentry, hbuf, hrip16, hblocked, hdone, hrdi, hrax2, hrax8, hrax15, hr12, hraxlt,
    hrbx, hflags6, hloop⟩ := hinvt t ht0
  have hos : S.OsOk S.genericContract os := by
    rw [scontract_eq_generic pEnds_text.2.2.1 pEnds_text.2.2.2.2] at hos0
    exact hos0
  have hio : (M.simage p_ends).io = S.genericContract.io := by
    have h := (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
    exact h
  have hcpu : hw.cpuFaults = false :=
    (hwOkS_facts (M := M) (p := p_ends)
      (by simp only [CodeModel.rowsOfS, ends_rowsOf hE]) hhw).1
  have hcoderip : ∃ i, (M.simage p_ends).code t.rip = some i := by
    have hlt : t.rip < endsTemplate.length := by
      rw [endsTemplate_length]
      omega
    exact ⟨(endsTemplate[t.rip]'hlt).1, by
      rw [ends_image_code hf ht]
      simp only [List.getElem?_eq_getElem hlt, Option.map_some]⟩
  have hsys := ends_syscall_rax hf ht hrax2 hrax8 hrax15 hrip16
  have hdonef_of : ∀ {c : Nat}, t.rip ≠ 9 → t.done = false := by
    intro c hc
    cases hd : t.done with
    | false => rfl
    | true => exact absurd (hdone hd) hc
  obtain ⟨t', ht'0, honly', hbuf', hentry', hclass⟩ :=
    step_class (ends_image_code hf ht) endsTemplate_kind hos hio hcpu honly ht0 hbuf hcoderip
      hsys hstep
  refine ⟨honly', ⟨t', ht'0⟩, fun tt htt => ?_⟩
  rw [ht'0] at htt
  cases htt
  rcases hclass with ⟨i, t'', he, hcodei, hexec, ⟨rfl, _, _⟩⟩ |
    ⟨r, he, hcodei, hrip', hdone', hblocked', hrax', hregq, hflags', hrlt⟩ |
    ⟨he, hcodei, hrax0step, hblocked', hrip', hreg', hflags', hdone'⟩ |
    ⟨he, rfl⟩ | ⟨rfl, hthreads⟩
  · have hdonex0 : t.done = false := by
      cases hstep with
      | exec hk hd hb hcode henc hexec' hbl hmf hsp =>
          rename_i k tt t' i m'
          by_cases hk0 : k = 0
          · subst hk0
            rw [ht0] at hk
            cases hk
            exact hd
          · rw [honly k hk0] at hk
            cases hk
      | drain => injection he
      | call => injection he
      | flush => injection he
      | evict => injection he
      | crash => injection he
      | fault => injection he
      | glitch => injection he
      | spec => injection he
      | outside => injection he
      | outsideRead => injection he
      | sampled => injection he
      | trap => injection he
      | flushDone => injection he
      | wait => injection he
      | splitTrap => injection he
      | outsideOffer => injection he
      | udTrap => injection he
    have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨
        t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨
        t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rcases hentry' with hentry'' | hcrash
    · have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
        have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
            t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
            t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
            t.rip = 16 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rw [ends_code_table hf ht, h] at hcodei <;>
          simp only [↓reduceIte, Option.some.injEq] at hcodei
        all_goals first
          | exact Or.inl h
          | exact Or.inr (Or.inl h)
          | exact Or.inr (Or.inr h)
          | cases hcodei
      rcases hrip27 with h | h | h
      · refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']
          exact hentry
        · rw [hrip', h]
          omega
        · intro hb
          rw [hblocked'] at hb
          cases hb
        · intro hd
          rw [hdone'] at hd
          rw [hrax2 h] at hd
          cases hd
        · intro _
          rw [hregq .rdi (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrdi (by omega)]
          exact word_zero
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr _
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ _
          rw [hrax']
          have hword : S.word r = r := Nat.mod_eq_of_lt hrlt
          rw [hword]
          exact hrlt
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr _
          exfalso
          rw [hrip', h] at hr
          omega
      · refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']
          exact hentry
        · rw [hrip', h]
          omega
        · intro hb
          rw [hblocked'] at hb
          cases hb
        · intro _
          rw [hrip', h]
        · intro _
          rw [hregq .rdi (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrdi (by omega)]
          exact word_zero
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _
          rw [hregq .rbx (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrbx (by omega)]
          exact word_one
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ hd'
          exfalso
          have hdt : t'.done = true := by
            rw [hdone', hrax8 h]
            rfl
          rw [hdt] at hd'
          cases hd'
      · refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hentry'']
          exact hentry
        · rw [hrip', h]
        · intro hb
          rw [hblocked'] at hb
          cases hb
        · intro hd
          rw [hdone'] at hd
          rw [hrax15 h] at hd
          cases hd
        · intro _
          rw [hregq .rdi (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrdi (by omega)]
          exact word_zero
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _ hr2
          exfalso
          rw [hrip', h] at hr2
          omega
        · intro _
          rw [hregq .rbx (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hrbx (by omega)]
          exact word_one
        · intro hr
          exfalso
          rw [hrip', h] at hr
          omega
        · intro _ _
          rw [hregq .r12 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
            hloop (by omega) (hdonef_of (c := 9) (by omega))]
          exact word_one
    · rw [hcrash] at he
      cases he
  · rcases hentry' with hentry'' | hcrash
    · have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
        have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
            t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
            t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
            t.rip = 16 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          rw [ends_code_table hf ht, h] at hcodei <;>
          simp only [↓reduceIte, Option.some.injEq] at hcodei
        all_goals first
          | exact Or.inl h
          | exact Or.inr (Or.inl h)
          | exact Or.inr (Or.inr h)
          | cases hcodei
      have hrip2 : t.rip = 2 := by
        rcases hrip27 with h | h | h
        · exact h
        · exfalso
          have h4 := hrax8 h
          omega
        · exfalso
          have h1 := hrax15 h
          omega
      refine ⟨?_, hbuf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hentry'']
        exact hentry
      · rw [hrip', hrip2]
        omega
      · intro _
        rw [hrip']
        exact hrip2
      · intro hd
        exfalso
        rw [hdone'] at hd
        have h9 := hdone hd
        omega
      · intro _
        rw [hreg']
        exact hrdi (by omega)
      · intro _
        rw [hreg']
        exact hrax0step
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr _
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr _
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr
        exfalso
        rw [hrip', hrip2] at hr
        omega
      · intro hr _
        exfalso
        rw [hrip', hrip2] at hr
        omega
    · rw [hcrash] at he
      cases he
  · have hrip0 : (S.Thread.start (os.restartRegs (s.starts + 1))
        (os.restartFlags (s.starts + 1))).rip = 0 := rfl
    refine ⟨rfl, rfl, Nat.zero_le 16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb
      cases hb
    · intro hd
      cases hd
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr _
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr _
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr _
      rw [hrip0] at hr
      exact absurd hr (by omega)
  · have ht0s : s.threads 0 = some t' := by
      rw [← hthreads]
      exact ht'0
    exact hinvt t' ht0s
