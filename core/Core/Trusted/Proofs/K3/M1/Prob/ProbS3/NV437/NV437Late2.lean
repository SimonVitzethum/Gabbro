module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.NV437.NV437Late

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- One filled pick from stage `9` on preserves the schedule path invariant. -/
theorem endsSchedPath_succ_late1b {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} (hk13 : 13 ≤ k) (hk16 : k ≤ 16)
    (ih : endsSchedPathInv M os hw hos k) : endsSchedPathInv M os hw hos (k + 1) := by
  obtain ⟨hreached, hinv, hstepsk, hfale, hfagt, hnotbadk, hthreadk, hofferk⟩ := ih
  have hinv0 : endsInv (S.lastS os (endsSchedPath M os hw hos k)) := hinv
  obtain ⟨honly, ⟨t, ht0⟩, hinvt, -⟩ := hinv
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
  have hkstage : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by
      omega
  rcases hkstage with hk | hk | hk | hk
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
    have hans : os.answer (S.lastS os (endsSchedPath M os hw hos 15)).hist (t.reg .rax) t.args
        (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
        (S.lastS os (endsSchedPath M os hw hos 15)).mapped
        (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
          (S.lastS os (endsSchedPath M os hw hos 15)).mapped) [] := by
      have hspec := Classical.choose_spec (hos.total (S.lastS os (endsSchedPath M os hw hos 15)).hist (t.reg .rax) t.args
        (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
        (S.lastS os (endsSchedPath M os hw hos 15)).mapped)
      obtain ⟨ps0, hans0⟩ := hspec
      have hps := os_ps_nil hos _ _ _ _ _ _ _ hans0
      subst hps
      simpa only [answerOf, hraxne, ↓reduceIte] using hans0
    have hcallstep : S.SStep (M.simage p_ends).code os hw
        (S.lastS os (endsSchedPath M os hw hos 15)) (.call 0 (t.reg .rax) t.args
          (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
            (S.lastS os (endsSchedPath M os hw hos 15)).mapped) [])
        (S.callState os hw (S.lastS os (endsSchedPath M os hw hos 15)) 0 t
          (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
            (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) := by
      refine S.SStep.call ht0 hdonef hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hinv0.2.2.2]; exact List.not_mem_nil)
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
      · exact hos.answerWord _ _ _ _ _ _ _ hans
      · intro p hp; cases hp
      · exact hans
    obtain ⟨t'', ht''0, -, hripcall, hdonecall, -, -, -, -, -⟩ :=
      call_props hos hio honly ht0 (Or.inr (Or.inl hrax1)) hcallstep
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 15 ++
          [(some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
              (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
              (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []),
            S.callState os hw (S.lastS os (endsSchedPath M os hw hos 15)) 0 t
              (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
                (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
                (S.lastS os (endsSchedPath M os hw hos 15)).mapped) [])]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 15) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.call 0 (t.reg .rax) t.args
        (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
          (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := by
      simp only [hrax1, hinput1]
      exact if_neg (fun hh => by cases hh)
    have hevnotbad : (S.SEv.call 0 (t.reg .rax) t.args
        (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
          (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []) ≠ .crash ∧
        ∀ a v, (S.SEv.call 0 (t.reg .rax) t.args
          (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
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
          (answerOf hos (S.lastS os (endsSchedPath M os hw hos 15)).hist 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos 15)).mem)
            (S.lastS os (endsSchedPath M os hw hos 15)).mapped) []).offer =
          (S.lastS os (endsSchedPath M os hw hos 15)).offer.erase (0, t.reg .rax) := callState_offer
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

end Gabbro.Core.Goal.M1
