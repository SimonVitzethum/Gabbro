module
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.NV437Late2
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- One filled pick from stage `9` on preserves the schedule path invariant. -/
theorem endsSchedPath_succ_late2 {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} (hk17 : 17 ≤ k)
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
  have hk4le : 4 ≤ k := Nat.le_trans (by decide) hk17
  have hkne4 : ¬ k = 4 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (by decide) hk17)
  have hk17le1 : 17 ≤ k + 1 := Nat.le_succ_of_le hk17
  have hk1ne2 : ¬ k + 1 = 2 := by
    intro hh
    rw [hh] at hk17le1
    exact absurd hk17le1 (by decide)
  have hk1ne3 : ¬ k + 1 = 3 := by
    intro hh
    rw [hh] at hk17le1
    exact absurd hk17le1 (by decide)
  have hk1ne4 : ¬ k + 1 = 4 := by
    intro hh
    rw [hh] at hk17le1
    exact absurd hk17le1 (by decide)
  have hmodlt : (k - 17) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hk161 : k + 1 - 17 = (k - 17) + 1 := by
    rw [Nat.add_comm k 1]; exact (Nat.add_sub_assoc hk17 1).trans (Nat.add_comm 1 (k - 17))
  have hstage : ∀ j, 17 ≤ j → stageRip j = 9 + (j - 17) % 8 := by
      intro j hj
      have htmp : stageRip ((j - 17) + 17) = 9 + (j - 17) % 8 := rfl
      rwa [Nat.sub_add_cancel hj] at htmp
  have hstagek : stageRip k = 9 + (k - 17) % 8 := hstage k hk17
  have hstagek1 : stageRip (k + 1) = 9 + ((k - 17) + 1) % 8 := by
    have h1 := hstage (k + 1) (Nat.le_succ_of_le hk17)
    rwa [hk161] at h1
  have hthread_exec : ∀ {t'' : S.Thread}, t''.rip = t.rip + 1 → t''.done = false →
      (∀ t', (S.lastS os (endsSchedPath M os hw hos (k + 1))).threads 0 = some t' → t' = t'') →
      (k - 17) % 8 ≠ 7 → ∀ t', (S.lastS os (endsSchedPath M os hw hos (k + 1))).threads 0 = some t' →
        t'.done = false ∧ t'.rip = stageRip (k + 1) ∧ (k + 1 = 2 → t'.blocked = false) ∧
        ((k + 1 = 3 ∨ k + 1 = 4) → t'.blocked = true) := by
    intro t'' hripnext hdonenext hth hmodne t' ht'
    have htt' : t' = t'' := hth t' ht'
    subst htt'
    have hmLeq : t.rip = 9 + (k - 17) % 8 := hripk.trans hstagek
    have hmlt : (k - 17) % 8 + 1 < 8 :=
      Nat.succ_lt_succ_iff.mpr (Nat.lt_of_le_of_ne (Nat.le_of_lt_add_one hmodlt) hmodne)
    refine ⟨hdonenext, ?_, fun hh => absurd hh hk1ne2, fun hh => ?_⟩
    · rw [hripnext, hmLeq, hstagek1, Nat.add_mod, show (1 : Nat) % 8 = 1 from rfl,
        Nat.mod_eq_of_lt hmlt]
      exact Nat.add_assoc 9 ((k - 17) % 8) 1
    · rcases hh with hh | hh
      · exact absurd hh hk1ne3
      · exact absurd hh hk1ne4
  have hripdisj : t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨
      t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by
    have hmLeq : t.rip = 9 + (k - 17) % 8 := hripk.trans hstagek
    have hm7 : (k - 17) % 8 ≤ 7 := Nat.le_of_lt_add_one hmodlt
    interval_cases h : (k - 17) % 8
    · exact Or.inl (by rw [hmLeq, h])
    · exact Or.inr (Or.inl (by rw [hmLeq, h]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hmLeq, h])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hmLeq, h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hmLeq, h])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hmLeq, h]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hmLeq, h])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hmLeq, h])))))))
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · have hmodne : (k - 17) % 8 ≠ 7 := by
        intro hm
        have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
        rw [hripL] at h16
        exact absurd h16 (by decide)
      exact hthread_exec (t'' := (t.set .rdi 0).next) rfl hdonef hth hmodne
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · have hmodne : (k - 17) % 8 ≠ 7 := by
        intro hm
        have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
        rw [hripL] at h16
        exact absurd h16 (by decide)
      exact hthread_exec (t'' := (t.set .rsi 0).next) rfl hdonef hth hmodne
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · have hmodne : (k - 17) % 8 ≠ 7 := by
        intro hm
        have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
        rw [hripL] at h16
        exact absurd h16 (by decide)
      exact hthread_exec (t'' := (t.set .rdx 0).next) rfl hdonef hth hmodne
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · have hmodne : (k - 17) % 8 ≠ 7 := by
        intro hm
        have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
        rw [hripL] at h16
        exact absurd h16 (by decide)
      exact hthread_exec (t'' := (t.set .r10 0).next) rfl hdonef hth hmodne
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · have hmodne : (k - 17) % 8 ≠ 7 := by
        intro hm
        have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
        rw [hripL] at h16
        exact absurd h16 (by decide)
      exact hthread_exec (t'' := (t.set .r8 0).next) rfl hdonef hth hmodne
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · have hmodne : (k - 17) % 8 ≠ 7 := by
        intro hm
        have h16 : t.rip = 16 := by rw [hripk, hstagek, hm]
        rw [hripL] at h16
        exact absurd h16 (by decide)
      exact hthread_exec (t'' := (t.set .rax 1).next) rfl hdonef hth hmodne
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · intro t' ht'
      have htt' : t' = t'' := hth t' ht'
      subst htt'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdonecall]
        exact decide_eq_false (by rw [hrax1]; decide)
      · have hmod6 : (k - 17) % 8 = 6 :=
          Nat.add_left_cancel ((hripk.trans hstagek).symm.trans
            (hripL.trans (by decide : (15 : Nat) = 9 + 6)))
        rw [hripcall, hstagek1, hripL, Nat.add_mod, show (1 : Nat) % 8 = 1 from rfl, hmod6]
      · intro hh; exact absurd hh hk1ne2
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh hk1ne3
        · exact absurd hh hk1ne4
    · have hofferk17 : (S.lastS os (endsSchedPath M os hw hos k)).offer = [] := by
        rw [hofferk, if_neg hkne4]
      have hcalloff : (S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t
          (answerOf hos 999 0 (t.reg .rax) t.args
            (t.view (S.lastS os (endsSchedPath M os hw hos k)).mem)
            (S.lastS os (endsSchedPath M os hw hos k)).mapped) []).offer =
          (S.lastS os (endsSchedPath M os hw hos k)).offer.erase (0, t.reg .rax) := callState_offer
      rw [hoff, hcalloff, hofferk17, hrax1, List.erase_nil,
        if_neg hk1ne4]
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
    · rw [hst, hstepsk, if_pos hk4le, if_pos (Nat.le_succ_of_le hk4le), Nat.sub_add_cancel (Nat.le_trans (by decide) hk17),
        Nat.add_sub_cancel_right]
    · intro hh; exact absurd hh (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (by decide) (Nat.le_succ_of_le hk17)))
    · intro _
      rw [hfa]; exact hfagt (Nat.le_trans (by decide) hk17)
    · intro t' ht'
      have htt' : t' = { t with rip := 9 } := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show (9 : Nat) = stageRip (k + 1)
        have hmod7 : (k - 17) % 8 = 7 :=
          Nat.add_left_cancel ((hripk.trans hstagek).symm.trans
            (hripL.trans (by decide : (16 : Nat) = 9 + 7)))
        rw [hstagek1, Nat.add_mod, show (1 : Nat) % 8 = 1 from rfl, hmod7]
      · intro hh; exact absurd hh hk1ne2
      · intro hh
        rcases hh with hh | hh
        · exact absurd hh hk1ne3
        · exact absurd hh hk1ne4
    · rw [hoff, hofferk, if_neg hkne4, if_neg hk1ne4]
end Gabbro.Core.Goal.M1
