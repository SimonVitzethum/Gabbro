module

public import Core.Trusted.Proofs.K3.M1.BigS.Class

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Preservation of `bigInv` and classification of an executed instruction and of a system call
  of the image of `p_big` (assignment K3-W4). An executed instruction either falls through
  (every constructor but the jumps; there the register `.rax` at a call site forces the
  `movRI` that staged it, and the fallthrough past address `7` is the jump over the division
  gadget) or jumps to a template target (never a call site, never `8`).
-/

/-- One executed instruction of the image preserves the invariant and is classified. -/
theorem big_step_exec {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {os : S.Os} {hw : S.SHw} {s s' : S.SState} {k : Nat} {t t' : S.Thread}
    {i : S.SInstr} {m' : S.Bytes} (hinv : bigInv s)
    (hk : s.threads k = some t) (hdone : t.done = false) (hblocked : t.blocked = false)
    (hcode : (M.simage p_big).code t.rip = some i)
    (hexec : S.Exec hw s.starts s.mem t i t' m')
    (hst' : s' = ⟨fun j => if j = k then some t' else s.threads j, m', s.durable,
      match i with
      | .xchg o _ | .cmpxchg o _ => (S.wordsOf (t.addr o) 8).map
          (fun w => (some k, w, S.read64 s.mem w, [])) ++ s.stale
      | .lfence => s.stale.map fun e => (e.1, e.2.1, e.2.2.1, k :: e.2.2.2)
      | _ => s.stale, s.starts,
      match i with
      | .div r => ((t.reg .rdx * S.wordMod + t.reg .rax) / t.reg r,
          (t.reg .rdx * S.wordMod + t.reg .rax) % t.reg r)
      | _ => s.quot, s.flushing, s.mapped, s.offer⟩) :
    bigInv s' ∧ bigClass (.exec k t.rip) := by
  obtain ⟨hinv_threads, hinv0, hinv_flushing⟩ := hinv
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv_threads k hk0] at hk
      cases hk
  subst hk0
  obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
  have hrip_lt : t.rip < 386 := by
    by_contra hc
    have hnone : bigTemplate[t.rip]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bigTemplate_length]; omega)
    rw [k3m1_big_image_code hS hT, hnone] at hcode
    simp only [Option.map_none] at hcode
    cases hcode
  obtain ⟨o, ho⟩ := big_code_mem hS hT hcode
  have htgt : ∀ {tg : Nat}, i = S.SInstr.jmp tg → tg < 386 ∧ tg ≠ 8 ∧ tg ≠ 374 := by
    intro tg htg
    exact bigTargets_facts ((bigTemplate_facts ho).2.1 tg (by rw [htg]))
  have htgcc : ∀ {cc : S.Cond} {tg : Nat}, i = S.SInstr.jcc cc tg → tg < 386 ∧ tg ≠ 8 ∧
      tg ≠ 374 := by
    intro cc tg htg
    exact bigTargets_facts ((bigTemplate_facts ho).2.2 cc tg (by rw [htg]))
  rw [hst']
  refine ⟨⟨?_, ?_, hinv_flushing⟩, ⟨rfl, hrip8⟩⟩
  · intro j hj
    change (if j = 0 then some t' else s.threads j) = none
    rw [if_neg hj]
    exact hinv_threads j hj
  · intro t'' ht''
    change (if (0 : Nat) = 0 then some t' else s.threads 0) = some t'' at ht''
    simp only [↓reduceIte, Option.some.injEq] at ht''
    subst ht''
    cases hexec with
    | movRI d imm =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ((t.set d imm).next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          cases hcode
          show S.word p.2 = p.2
          exact Nat.mod_eq_of_lt (bigCallTable_num_lt hp)
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | movRR d s =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ((t.set d (t.reg s)).next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | load d o =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ((t.set d (S.read64 (t.view s.mem) (t.addr o))).next).rip =
              t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | store o s =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ({ t.next with buf := t.buf ++
              [⟨t.addr o, S.bytesOf (t.reg s)⟩] } : S.Thread).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | alu o d s =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ({ (t.set d (o.eval (t.reg d) (t.reg s))).next with
              flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg d) (t.reg s) } :
              S.Thread).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | div s _ _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ({ ((t.set .rax ((t.reg .rdx * S.wordMod + t.reg .rax) / t.reg s)).set
              .rdx ((t.reg .rdx * S.wordMod + t.reg .rax) % t.reg s)).next with
              flags := hw.divFlags t.flags (t.reg .rdx * S.wordMod + t.reg .rax) (t.reg s) } :
              S.Thread).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | cmp a b =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) } : S.Thread).rip =
              t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | jmp k =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show k ≤ 386
          have hk := htgt rfl
          omega
        · show k ≠ 8
          exact (htgt rfl).2.1
        · intro _ p hp hrip'
          have hpp : (p.1, p.2) ∈ bigCallTable := by
            rw [Prod.eta]
            exact hp
          have hkT : k ∈ bigJumpTargets := (bigTemplate_facts ho).2.1 k rfl
          exact absurd hrip'.symm (bigCallTable_avoid hpp k hkT)
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | jccTaken cc k _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show k ≤ 386
          have hk := htgcc rfl
          omega
        · show k ≠ 8
          exact (htgcc rfl).2.1
        · intro _ p hp hrip'
          have hpp : (p.1, p.2) ∈ bigCallTable := by
            rw [Prod.eta]
            exact hp
          have hkT : k ∈ bigJumpTargets := (bigTemplate_facts ho).2.2 cc k rfl
          exact absurd hrip'.symm (bigCallTable_avoid hpp k hkT)
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | jccNext cc k _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : (t.next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | xchg o r _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ((t.set r (S.read64 s.mem (t.addr o))).next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | cmpxchgEq o r _ _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ({ t.next with
              flags := S.cmpFlags (t.reg .rax) (S.read64 s.mem (t.addr o)) } : S.Thread).rip =
              t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | cmpxchgNe o r _ _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ({ (t.set .rax (S.read64 s.mem (t.addr o))).next with
              flags := S.cmpFlags (t.reg .rax) (S.read64 s.mem (t.addr o)) } : S.Thread).rip =
              t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | mfence _ =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : (t.next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | hash d a b =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : (t.afterRow (hw.undef t.rip t.flags (t.reg a) (t.reg b)) d
              (hw.hash (t.reg a) (t.reg b))).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | setcc d cc =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : ((t.set d (S.word (t.reg d / 256 * 256 +
              if cc.holds t.flags then 1 else 0))).next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | mac d k a =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : (t.afterRow (hw.undef t.rip t.flags 0 (t.reg a)) d
              (hw.mac (hw.keyOf (t.reg k) s.starts) (t.reg a))).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd
    | lfence =>
        refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
        · show t.rip + 1 ≤ 386
          omega
        · show t.rip + 1 ≠ 8
          by_cases h7 : t.rip = 7
          · rw [h7, big_code7 hS hT] at hcode
            injection hcode with hcode'; cases hcode'
          · omega
        · intro _ p hp hrip'
          have h1 : (t.next).rip = t.rip + 1 := rfl
          have hrip'' : t.rip = p.1 - 1 := by omega
          have hfact := big_code_pred hS hT hp
          rw [← hrip''] at hfact
          rw [hfact] at hcode
          injection hcode with hcode'; cases hcode'
        · intro hb
          change t.blocked = true at hb
          rw [hblocked] at hb
          cases hb
        · intro hd
          change t.done = true at hd
          rw [hdone] at hd
          cases hd

end Gabbro.Core.Goal.M1
