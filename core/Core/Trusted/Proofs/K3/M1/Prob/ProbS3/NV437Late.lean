module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.NV437Step2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  One filled pick on the schedule path of `p_ends` in the sending loop (assignment
  K3-W9, for NV:437): an executed instruction, the sending call, or the loop jump
  preserves the path invariant.
-/

/-- One filled pick from stage `9` on preserves the schedule path invariant. -/
theorem endsSchedPath_succ_late1a {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} (hk9 : 9 ≤ k) (hk12 : k ≤ 12)
    (ih : endsSchedPathInv M os hw hos k) : endsSchedPathInv M os hw hos (k + 1) := by
  obtain ⟨hreached, hinv, hstepsk, hfale, hfagt, hnotbadk, hthreadk, hofferk⟩ := ih
  have hinv0 : endsInv (S.lastS os (endsSchedPath M os hw hos k)) := hinv
  obtain ⟨honly, ⟨t, ht0⟩, hinvt⟩ := hinv
  obtain ⟨hentryt, hbuft, hrip16, hblockedc, hdonec, hrdi, hrax2c, hrax8c, hrax15c, hr12c,
    hraxltc, hrbxc, hflags6c, hloopc⟩ := hinvt t ht0
  obtain ⟨hdonef, hripk, hblocked2, hblocked34⟩ := hthreadk t ht0
  have hio : (M.simage p_ends).io = S.genericContract.io :=
    (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
  have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
    rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
    simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
  have hstops_ne : ∀ {n : Nat}, n ≠ 8 → ∀ args, os.stops n args ≠ some 0 := by
    intro n hn args hstop
    have h1 := ((hos.stops n args 0).mp hstop).1
    change decide (n = 8) = true at h1
    simp only [decide_eq_true_eq] at h1
    exact hn h1
  have hspawn_none : ∀ {n : Nat}, n ≠ 3 → ∀ args, os.spawn n args = none := by
    intro n hn args
    cases hsp : os.spawn n args with
    | none => rfl
    | some e =>
        have h1 := (hos.spawns n args e.1 e.2 (by rw [hsp])).1
        exact absurd h1 hn
  have hkstage : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by
      omega
  rcases hkstage with hk | hk | hk | hk
  · have hk9cases : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by
      omega
    rcases hk9cases with hk | hk | hk | hk | hk | hk | hk | hk
  · subst hk
    have hrip9 : t.rip = 9 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdi 0) := by
      rw [ends_code_table hf ht, hrip9]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
      hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 9)) =
        none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 9 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 9))
            ((t.set .rdi 0).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 9) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧
        ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v := by
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .rdi 0).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 10; rw [hrip9]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    · rw [hoff, hofferk,
        if_neg (by decide : ¬ (9 : Nat) = 4), if_neg (by decide : ¬ (10 : Nat) = 4)]
  · subst hk
    have hrip10 : t.rip = 10 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .rsi 0) := by
      rw [ends_code_table hf ht, hrip10]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
      hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 10)) =
        none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 10 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 10))
            ((t.set .rsi 0).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 10) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧
        ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v := by
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .rsi 0).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 11; rw [hrip10]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    · rw [hoff, hofferk,
        if_neg (by decide : ¬ (10 : Nat) = 4), if_neg (by decide : ¬ (11 : Nat) = 4)]
  · subst hk
    have hrip11 : t.rip = 11 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdx 0) := by
      rw [ends_code_table hf ht, hrip11]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
      hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 11)) =
        none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 11 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 11))
            ((t.set .rdx 0).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 11) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧
        ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v := by
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .rdx 0).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 12; rw [hrip11]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    · rw [hoff, hofferk,
        if_neg (by decide : ¬ (11 : Nat) = 4), if_neg (by decide : ¬ (12 : Nat) = 4)]
  · subst hk
    have hrip12 : t.rip = 12 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .r10 0) := by
      rw [ends_code_table hf ht, hrip12]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
      hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 12)) =
        none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 12 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 12))
            ((t.set .r10 0).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 12) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧
        ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v := by
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .r10 0).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 13; rw [hrip12]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    · rw [hoff, hofferk,
        if_neg (by decide : ¬ (12 : Nat) = 4), if_neg (by decide : ¬ (13 : Nat) = 4)]

end Gabbro.Core.Goal.M1
