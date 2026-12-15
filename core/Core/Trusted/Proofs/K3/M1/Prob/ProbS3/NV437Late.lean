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
theorem endsSchedPath_succ_late {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} (hk9 : 9 ≤ k)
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
  have hkstage : (9 ≤ k ∧ k ≤ 16) ∨ 17 ≤ k := by omega
  rcases hkstage with ⟨hk9', hk16⟩ | hk17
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
    · subst hk
      have hrip13 : t.rip = 13 := hripk
      have hcode : (M.simage p_ends).code t.rip = some (.movRI .r8 0) := by
        rw [ends_code_table hf ht, hrip13]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 13)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos 13 ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 13))
              ((t.set .r8 0).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 13) + 1 := by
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
        have htt' : t' = (t.set .r8 0).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip 14; rw [hrip13]; rfl
        · intro hh; exact absurd hh (by decide)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
      · rw [hoff, hofferk,
          if_neg (by decide : ¬ (13 : Nat) = 4), if_neg (by decide : ¬ (14 : Nat) = 4)]
    · subst hk
      have hrip14 : t.rip = 14 := hripk
      have hcode : (M.simage p_ends).code t.rip = some (.movRI .rax 1) := by
        rw [ends_code_table hf ht, hrip14]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 14)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos 14 ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 14))
              ((t.set .rax 1).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 14) + 1 := by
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
        have htt' : t' = (t.set .rax 1).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip 15; rw [hrip14]; rfl
        · intro hh; exact absurd hh (by decide)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
      · rw [hoff, hofferk,
          if_neg (by decide : ¬ (14 : Nat) = 4), if_neg (by decide : ¬ (15 : Nat) = 4)]
    · subst hk
      have hrip15 : t.rip = 15 := hripk
      have hcode : (M.simage p_ends).code t.rip = some .syscall := by
        rw [ends_code_table hf ht, hrip15]; rfl
      have hrax1 : t.reg .rax = 1 := hrax15c hrip15
      have hraxne : ¬ t.reg .rax = 0 := by rw [hrax1]; decide
      have hinput1 : (M.simage p_ends).io.input 1 t.args = none := by
        rw [hio]; rfl
      have hpickA := schedPick_call_other (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hraxne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 15)) =
          none := by
        rw [hpickA]; simp only [S.drawS, hrax1, hinput1]
      have hans : os.answer (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
          (S.lastS os (endsSchedPath M os hw hos 15)).mapped
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
            (S.lastS os (endsSchedPath M os hw hos 15)).mapped) [] := by
        have hspec := Classical.choose_spec (hos.total (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
          (S.lastS os (endsSchedPath M os hw hos 15)).mapped)
        obtain ⟨ps0, hans0⟩ := hspec
        have hps := os_ps_nil hos _ _ _ _ _ _ hans0
        subst hps
        simpa only [answerOf, hraxne, ↓reduceIte] using hans0
      have hcallstep : S.SStep (M.simage p_ends).code os hw
          (S.lastS os (endsSchedPath M os hw hos 15)) (.call 0 (t.reg .rax) t.args
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
              (S.lastS os (endsSchedPath M os hw hos 15)).mapped) [])
          (S.callState os hw (S.lastS os (endsSchedPath M os hw hos 15)) 0 t
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
              (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) := by
        refine S.SStep.call ht0 hdonef hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact hstops_ne (by rw [hrax1]; decide) t.args
        · intro hsp
          rw [hspawn_none (by rw [hrax1]; decide)] at hsp
          cases hsp
        · intro nb _
          simp only [hbuft, List.append_nil, List.length_nil]
          exact Nat.zero_le _
        · intro hb
          have hblockf : os.blocks (t.reg .rax) t.args = false := by
            rw [hos.blocksAgree, hrax1]; rfl
          rw [hblockf] at hb
          cases hb
        · exact hos.answerWord _ _ _ _ _ _ hans
        · intro p hp; cases hp
        · exact hans
      obtain ⟨t'', ht''0, -, hripcall, hdonecall, -, -, -, -, -⟩ :=
        call_props hos hio honly ht0 (Or.inr (Or.inl hrax1)) hcallstep
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos 15 ++
            [(some (.call 0 (t.reg .rax) t.args
              (answerOf hos 999 0 (t.reg .rax) t.args
                (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
                (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []),
              S.callState os hw (S.lastS os (endsSchedPath M os hw hos 15)) 0 t
                (answerOf hos 999 0 (t.reg .rax) t.args
                  (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
                  (S.lastS os (endsSchedPath M os hw hos 15)).mapped) [])]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 15) + 1 := by
        rw [stepsOfS_append]
        simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
          ↓reduceIte]
      have hfa_match : (match some (S.SEv.call 0 (t.reg .rax) t.args
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
            (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) with
          | some (.call _ n args r _) =>
            if (M.simage p_ends).io.input n args = some 0 then some r else none
          | _ => none) = none := by
        simp only [hrax1, hinput1]
        exact if_neg (fun hh => by cases hh)
      have hevnotbad : (S.SEv.call 0 (t.reg .rax) t.args
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
            (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) ≠ .crash ∧
          ∀ a v, (S.SEv.call 0 (t.reg .rax) t.args
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
              (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) ≠ .fault a v := by
        refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> cases hh
      obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_exec hE hf ht hos hos0 hhw
        hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad ht''0
      refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
      · rw [hst, hstepsk]; decide
      · intro hh; exact absurd hh (by decide)
      · intro _
        rw [hfa]; exact hfagt (by decide)
      · intro t' ht'
        have htt' : t' = t'' := hth t' ht'
        subst htt'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hdonecall]
          exact decide_eq_false (by rw [hrax1]; decide)
        · rw [hripcall, hrip15]; decide
        · intro hh; exact absurd hh (by decide)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
      · have hoff15 : (S.lastS os (endsSchedPath M os hw hos 15)).offer = [] := by
          rw [hofferk, if_neg (by decide : ¬ (15 : Nat) = 4)]
        have hcalloff : (S.callState os hw (S.lastS os (endsSchedPath M os hw hos 15)) 0 t
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
              (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []).offer =
            (S.lastS os (endsSchedPath M os hw hos 15)).offer.erase (0, t.reg .rax) := rfl
        rw [hoff, hcalloff, hoff15, hrax1, List.erase_nil,
          if_neg (by decide : ¬ (16 : Nat) = 4)]
    · subst hk
      have hrip16' : t.rip = 16 := hripk
      have hcode : (M.simage p_ends).code t.rip = some (.jmp 9) := by
        rw [ends_code_table hf ht, hrip16']; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_jmp (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 16)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos 16 ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 16))
              ({ t with rip := 9 }))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 16) + 1 := by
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
        have htt' : t' = { t with rip := 9 } := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show (9 : Nat) = stageRip 17; decide
        · intro hh; exact absurd hh (by decide)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
      · rw [hoff, hofferk,
          if_neg (by decide : ¬ (16 : Nat) = 4), if_neg (by decide : ¬ (17 : Nat) = 4)]
  · have hstagek : stageRip k = 9 + (k - 17) % 8 := by
      have hk17eq : k = (k - 17) + 17 := by omega
      have htmp : stageRip ((k - 17) + 17) = 9 + (k - 17) % 8 := rfl
      rw [← hk17eq] at htmp
      exact htmp
    have hstagek1 : stageRip (k + 1) = 9 + (k - 16) % 8 := by
      have hk1eq : k + 1 = (k - 16) + 17 := by omega
      have htmp : stageRip ((k - 16) + 17) = 9 + (k - 16) % 8 := rfl
      rw [← hk1eq] at htmp
      exact htmp
    have hb9 : 9 ≤ t.rip := by
      rw [hripk, hstagek]; exact Nat.le_add_right 9 _
    have hb16 : t.rip ≤ 16 := by
      rw [hripk, hstagek]; omega
    have hripdisj : t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨
        t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by omega
    rcases hripdisj with hripL | hripL | hripL | hripL | hripL | hripL | hripL | hripL
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdi 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ((t.set .rdi 0).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = (t.set .rdi 0).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip (k + 1)
          rw [hstagek1, hripL]
          have hmodne : (k - 17) % 8 ≠ 7 := by
            intro hm
            have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
            rw [hripL] at h16
            exact absurd h16 (by decide)
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rsi 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ((t.set .rsi 0).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = (t.set .rsi 0).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip (k + 1)
          rw [hstagek1, hripL]
          have hmodne : (k - 17) % 8 ≠ 7 := by
            intro hm
            have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
            rw [hripL] at h16
            exact absurd h16 (by decide)
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdx 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ((t.set .rdx 0).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = (t.set .rdx 0).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip (k + 1)
          rw [hstagek1, hripL]
          have hmodne : (k - 17) % 8 ≠ 7 := by
            intro hm
            have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
            rw [hripL] at h16
            exact absurd h16 (by decide)
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .r10 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ((t.set .r10 0).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = (t.set .r10 0).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip (k + 1)
          rw [hstagek1, hripL]
          have hmodne : (k - 17) % 8 ≠ 7 := by
            intro hm
            have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
            rw [hripL] at h16
            exact absurd h16 (by decide)
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .r8 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ((t.set .r8 0).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = (t.set .r8 0).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip (k + 1)
          rw [hstagek1, hripL]
          have hmodne : (k - 17) % 8 ≠ 7 := by
            intro hm
            have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
            rw [hripL] at h16
            exact absurd h16 (by decide)
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rax 1) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ((t.set .rax 1).next))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = (t.set .rax 1).next := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show t.rip + 1 = stageRip (k + 1)
          rw [hstagek1, hripL]
          have hmodne : (k - 17) % 8 ≠ 7 := by
            intro hm
            have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
            rw [hripL] at h16
            exact absurd h16 (by decide)
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some .syscall := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hrax1 : t.reg .rax = 1 := hrax15c hripL
      have hraxne : ¬ t.reg .rax = 0 := by rw [hrax1]; decide
      have hinput1 : (M.simage p_ends).io.input 1 t.args = none := by
        rw [hio]; rfl
      have hpickA := schedPick_call_other (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hraxne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; simp only [S.drawS, hrax1, hinput1]
      have hans : os.answer (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
          (S.lastS os (endsSchedPath M os hw hos k)).mapped
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
            (S.lastS os (endsSchedPath M os hw hos k)).mapped) [] := by
        have hspec := Classical.choose_spec (hos.total (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
          (S.lastS os (endsSchedPath M os hw hos k)).mapped)
        obtain ⟨ps0, hans0⟩ := hspec
        have hps := os_ps_nil hos _ _ _ _ _ _ hans0
        subst hps
        simpa only [answerOf, hraxne, ↓reduceIte] using hans0
      have hcallstep : S.SStep (M.simage p_ends).code os hw
          (S.lastS os (endsSchedPath M os hw hos k)) (.call 0 (t.reg .rax) t.args
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
              (S.lastS os (endsSchedPath M os hw hos k)).mapped) [])
          (S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
              (S.lastS os (endsSchedPath M os hw hos k)).mapped) []) := by
        refine S.SStep.call ht0 hdonef hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact hstops_ne (by rw [hrax1]; decide) t.args
        · intro hsp
          rw [hspawn_none (by rw [hrax1]; decide)] at hsp
          cases hsp
        · intro nb _
          simp only [hbuft, List.append_nil, List.length_nil]
          exact Nat.zero_le _
        · intro hb
          have hblockf : os.blocks (t.reg .rax) t.args = false := by
            rw [hos.blocksAgree, hrax1]; rfl
          rw [hblockf] at hb
          cases hb
        · exact hos.answerWord _ _ _ _ _ _ hans
        · intro p hp; cases hp
        · exact hans
      obtain ⟨t'', ht''0, -, hripcall, hdonecall, -, -, -, -, -⟩ :=
        call_props hos hio honly ht0 (Or.inr (Or.inl hrax1)) hcallstep
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.call 0 (t.reg .rax) t.args
              (answerOf hos 999 0 (t.reg .rax) t.args
                (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
                (S.lastS os (endsSchedPath M os hw hos k)).mapped) []),
              S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t
                (answerOf hos 999 0 (t.reg .rax) t.args
                  (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
                  (S.lastS os (endsSchedPath M os hw hos k)).mapped) [])]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
        rw [stepsOfS_append]
        simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
          ↓reduceIte]
      have hfa_match : (match some (S.SEv.call 0 (t.reg .rax) t.args
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
            (S.lastS os (endsSchedPath M os hw hos k)).mapped) []) with
          | some (.call _ n args r _) =>
            if (M.simage p_ends).io.input n args = some 0 then some r else none
          | _ => none) = none := by
        simp only [hrax1, hinput1]
        exact if_neg (fun hh => by cases hh)
      have hevnotbad : (S.SEv.call 0 (t.reg .rax) t.args
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
            (S.lastS os (endsSchedPath M os hw hos k)).mapped) []) ≠ .crash ∧
          ∀ a v, (S.SEv.call 0 (t.reg .rax) t.args
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
              (S.lastS os (endsSchedPath M os hw hos k)).mapped) []) ≠ .fault a v := by
        refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> cases hh
      obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_exec hE hf ht hos hos0 hhw
        hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad ht''0
      refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = t'' := hth t' ht'
        subst htt'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hdonecall]
          exact decide_eq_false (by rw [hrax1]; decide)
        · rw [hripcall, hstagek1]
          have hmod6 : (k - 17) % 8 = 6 := by omega
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · have hofferk17 : (S.lastS os (endsSchedPath M os hw hos k)).offer = [] := by
          rw [hofferk, if_neg (show ¬ k = 4 by omega)]
        have hcalloff : (S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t
            (answerOf hos 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
              (S.lastS os (endsSchedPath M os hw hos k)).mapped) []).offer =
            (S.lastS os (endsSchedPath M os hw hos k)).offer.erase (0, t.reg .rax) := rfl
        rw [hoff, hcalloff, hofferk17, hrax1, List.erase_nil,
          if_neg (show ¬ k + 1 = 4 by omega)]
    · have hcode : (M.simage p_ends).code t.rip = some (.jmp 9) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_jmp (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      have hdraw : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
          none := by
        rw [hpickA]; rfl
      have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
          (endsSchedPath M os hw hos k ++
            [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos k))
              ({ t with rip := 9 }))]) =
          S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 := by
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
      · rw [hst, hstepsk, if_pos (show 4 ≤ k by omega), if_pos (show 4 ≤ k + 1 by omega)]
        omega
      · intro hh; exact absurd hh (by omega)
      · intro _
        rw [hfa]; exact hfagt (by omega)
      · intro t' ht'
        have htt' : t' = { t with rip := 9 } := hth t' ht'
        subst htt'
        refine ⟨hdonef, ?_, ?_, ?_⟩
        · show (9 : Nat) = stageRip (k + 1)
          rw [hstagek1]
          have hmod7 : (k - 17) % 8 = 7 := by omega
          omega
        · intro hh; exact absurd hh (by omega)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by omega)
      · rw [hoff, hofferk, if_neg (show ¬ k = 4 by omega), if_neg (show ¬ k + 1 = 4 by omega)]

end Gabbro.Core.Goal.M1