module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.NV437

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  One filled pick on the schedule path of `p_ends` before the sending loop (assignment
  K3-W9, for NV:437): an executed instruction of thread `0` preserves the path
  invariant, counting one step, leaving the first answer and the offer unchanged.
-/

/-- One undrawn executed pick into `execState` preserves reachability, the invariant,
    and the offer, counts one step, and does not change the first answer. -/
theorem endsSchedPath_succ_execState {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} {t t'' : S.Thread} {ev : S.SEv}
    (hreached : S.ReachedS (M.simage p_ends) os hw
      (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k))
    (hinv : endsInv (S.lastS os (endsSchedPath M os hw hos k)))
    (ht0 : (S.lastS os (endsSchedPath M os hw hos k)).threads 0 = some t)
    (hentryt : t.entry = 0)
    (hnotbadk : ∀ ch ∈ endsSchedPath M os hw hos k, ch.1 ≠ some .crash ∧
      ∀ a v, ch.1 ≠ some (.fault a v))
    (hpick : schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k) =
      (some ev, execState (S.lastS os (endsSchedPath M os hw hos k)) t''))
    (hdraw : S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) = none)
    (hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos k ++
          [(some ev, execState (S.lastS os (endsSchedPath M os hw hos k)) t'')]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1)
    (hfa_match : (match some ev with
      | some (.call _ n args r _) =>
        if (M.simage p_ends).io.input n args = some 0 then some r else none
      | _ => none) = none)
    (hevnotbad : ev ≠ .crash ∧ ∀ a v, ev ≠ .fault a v) :
    S.ReachedS (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 0)
        (endsSchedPath M os hw hos (k + 1)) ∧
      endsInv (S.lastS os (endsSchedPath M os hw hos (k + 1))) ∧
      S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos (k + 1)) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 ∧
      S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos (k + 1)) =
        S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) ∧
      (∀ ch ∈ endsSchedPath M os hw hos (k + 1), ch.1 ≠ some .crash ∧
        ∀ a v, ch.1 ≠ some (.fault a v)) ∧
      (S.lastS os (endsSchedPath M os hw hos (k + 1))).offer =
        (S.lastS os (endsSchedPath M os hw hos k)).offer ∧
      (∀ t', (S.lastS os (endsSchedPath M os hw hos (k + 1))).threads 0 = some t' → t' = t'') := by
  have htnext : (execState (S.lastS os (endsSchedPath M os hw hos k)) t'').threads 0 =
      some t'' := rfl
  obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_exec hE hf ht hos hos0 hhw
    hreached hinv ht0 hentryt hnotbadk hpick hdraw hsteps_inc hfa_match hevnotbad htnext
  refine ⟨hr, hi, hst, hfa, hnotb, ?_, hth⟩
  exact hoff

/-- One filled pick before the sending loop preserves the schedule path invariant. -/
theorem endsSchedPath_succ_early {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} (hk8 : k ≤ 8)
    (ih : endsSchedPathInv M os hw hos k) : endsSchedPathInv M os hw hos (k + 1) := by
  obtain ⟨hreached, hinv, hstepsk, hfale, hfagt, hnotbadk, hthreadk, hofferk⟩ := ih
  have hinv0 : endsInv (S.lastS os (endsSchedPath M os hw hos k)) := hinv
  obtain ⟨honly, ⟨t, ht0⟩, hinvt⟩ := hinv
  obtain ⟨hentryt, hbuft, hrip16, hblockedc, hdonec, hrdi, hrax2c, hrax8c, hrax15c, hr12c,
    hraxltc, hrbxc, hflags6c, hloopc⟩ := hinvt t ht0
  obtain ⟨hdonef, hripk, hblocked2, hblocked34⟩ := hthreadk t ht0
  have hbefore : S.beforeHwS (endsSchedPath M os hw hos k) = endsSchedPath M os hw hos k :=
    beforeHwS_of_not_bad hnotbadk
  have hpriv0 : (0 : Nat) < 2 ^ 64 := by
    have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22
    omega
  have hvalid : S.ValidS (M.simage p_ends) os hw
      (schedPick (M.simage p_ends) os hw hos 999 0) :=
    sched_valid_ends hE hf ht hos hos0 hhw 0 hpriv0
  obtain ⟨-, -, hcompk, -⟩ := endsHistInv_of_reached hE hf ht hos hos0 hhw hvalid hreached
  have ht0b : (S.lastS os (S.beforeHwS (endsSchedPath M os hw hos k))).threads 0 = some t := by
    rw [hbefore]; exact ht0
  obtain ⟨haiff, hav, harax, har12, haloop, hstepsb⟩ := hcompk t ht0b
  rw [hbefore] at haiff hav harax har12 haloop hstepsb
  have hio : (M.simage p_ends).io = S.genericContract.io :=
    (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
  have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
    rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
    simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
  have hrandom0 : (M.simage p_ends).decl.random 0 = [1, 1] := pEnds_decl.2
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
  have hkstage : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    omega
  rcases hkstage with hk | hk | hk | hk | hk | hk | hk | hk | hk
  · subst hk
    have hrip0 : t.rip = 0 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdi 0) := by
      rw [ends_code_table hf ht, hrip0]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 0)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 0 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 0))
            ((t.set .rdi 0).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 0) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧ ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro _
      rw [hfa]; exact hfale (by decide)
    · intro hh; exact absurd hh (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .rdi 0).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 1; rw [hrip0]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    rw [hoff, hofferk, if_neg (by decide : ¬ (0 : Nat) = 4),
      if_neg (by decide : ¬ (1 : Nat) = 4)]
  · subst hk
    have hrip1 : t.rip = 1 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .rax 0) := by
      rw [ends_code_table hf ht, hrip1]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 1)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 1 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 1))
            ((t.set .rax 0).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 1) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧ ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    have hblocked1false : t.blocked = false := by
      cases hb : t.blocked with
      | false => rfl
      | true => exact absurd (hblockedc hb) (by rw [hrip1]; decide)
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro _
      rw [hfa]; exact hfale (by decide)
    · intro hh; exact absurd hh (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .rax 0).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 2; rw [hrip1]; rfl
      · intro _; exact hblocked1false
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    rw [hoff, hofferk, if_neg (by decide : ¬ (1 : Nat) = 4),
      if_neg (by decide : ¬ (2 : Nat) = 4)]
  · subst hk
    have hrip2 : t.rip = 2 := hripk
    have hcode : (M.simage p_ends).code t.rip = some .syscall := by
      rw [ends_code_table hf ht, hrip2]; rfl
    have hrax0 : t.reg .rax = 0 := hrax2c hrip2
    have hblockedf : t.blocked = false := hblocked2 rfl
    have hpickA := schedPick_wait (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hrax0 hblockedf
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 2)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 2 ++
          [(some (.wait 0), (⟨fun j => if j = 0 then some { t with blocked := true }
            else (S.lastS os (endsSchedPath M os hw hos 2)).threads j,
            (S.lastS os (endsSchedPath M os hw hos 2)).mem,
            (S.lastS os (endsSchedPath M os hw hos 2)).durable,
            (S.lastS os (endsSchedPath M os hw hos 2)).stale,
            (S.lastS os (endsSchedPath M os hw hos 2)).starts,
            (S.lastS os (endsSchedPath M os hw hos 2)).quot,
            (S.lastS os (endsSchedPath M os hw hos 2)).flushing,
            (S.lastS os (endsSchedPath M os hw hos 2)).mapped,
            (S.lastS os (endsSchedPath M os hw hos 2)).offer⟩ : S.SState))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 2) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.wait 0) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.wait 0) ≠ .crash ∧ ∀ a v, (S.SEv.wait 0) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    have htnext : ((⟨fun j => if j = 0 then some { t with blocked := true }
        else (S.lastS os (endsSchedPath M os hw hos 2)).threads j,
        (S.lastS os (endsSchedPath M os hw hos 2)).mem,
        (S.lastS os (endsSchedPath M os hw hos 2)).durable,
        (S.lastS os (endsSchedPath M os hw hos 2)).stale,
        (S.lastS os (endsSchedPath M os hw hos 2)).starts,
        (S.lastS os (endsSchedPath M os hw hos 2)).quot,
        (S.lastS os (endsSchedPath M os hw hos 2)).flushing,
        (S.lastS os (endsSchedPath M os hw hos 2)).mapped,
        (S.lastS os (endsSchedPath M os hw hos 2)).offer⟩ : S.SState)).threads 0 =
        some { t with blocked := true } := rfl
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_exec hE hf ht hos hos0 hhw
      hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad htnext
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro _
      rw [hfa]; exact hfale (by decide)
    · intro hh; exact absurd hh (by decide)
    · intro t' ht'
      have htt' : t' = { t with blocked := true } := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip = stageRip 3; rw [hrip2]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro _; rfl
    rw [hoff, hofferk, if_neg (by decide : ¬ (2 : Nat) = 4),
      if_neg (by decide : ¬ (3 : Nat) = 4)]
  · subst hk
    have hrip2 : t.rip = 2 := hripk
    have hcode : (M.simage p_ends).code t.rip = some .syscall := by
      rw [ends_code_table hf ht, hrip2]; rfl
    have hrax0 : t.reg .rax = 0 := hrax2c hrip2
    have hblockedtrue : t.blocked = true := hblocked34 (Or.inl rfl)
    have hblockedf : ¬ t.blocked = false := fun hh => by rw [hblockedtrue] at hh; cases hh
    have hofferk3 : (S.lastS os (endsSchedPath M os hw hos 3)).offer = [] := by
      rw [hofferk, if_neg (by decide : ¬ (3 : Nat) = 4)]
    have hoffer : (0, t.reg .rax) ∉ (S.lastS os (endsSchedPath M os hw hos 3)).offer := by
      rw [hofferk3, hrax0]; exact fun hh => by cases hh
    have hpickA := schedPick_offer (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hrax0 hblockedf hoffer
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 3)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 3 ++
          [(some (.offer 0 (t.reg .rax)),
            { S.lastS os (endsSchedPath M os hw hos 3) with
              offer := (0, t.reg .rax) :: (S.lastS os (endsSchedPath M os hw hos 3)).offer })]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 3) + 0 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
    have hfa_match : (match some (S.SEv.offer 0 (t.reg .rax)) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.offer 0 (t.reg .rax)) ≠ .crash ∧
        ∀ a v, (S.SEv.offer 0 (t.reg .rax)) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    have htnext : ({ S.lastS os (endsSchedPath M os hw hos 3) with
        offer := (0, t.reg .rax) :: (S.lastS os (endsSchedPath M os hw hos 3)).offer } :
        S.SState).threads 0 = some t := ht0
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_exec hE hf ht hos hos0 hhw
      hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad htnext
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro _
      rw [hfa]; exact hfale (by decide)
    · intro hh; exact absurd hh (by decide)
    · intro t' ht'
      have htt' : t' = t := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip = stageRip 4; rw [hrip2]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro _; exact hblockedtrue
    · rw [hoff]
      show (0, t.reg .rax) :: (S.lastS os (endsSchedPath M os hw hos 3)).offer =
        if 4 = 4 then [(0, 0)] else []
      rw [hofferk3, hrax0]; simp only [↓reduceIte]
  · subst hk
    have hrip2 : t.rip = 2 := hripk
    have hcode : (M.simage p_ends).code t.rip = some .syscall := by
      rw [ends_code_table hf ht, hrip2]; rfl
    have hrax0 : t.reg .rax = 0 := hrax2c hrip2
    have hblockedtrue : t.blocked = true := hblocked34 (Or.inr rfl)
    have hblockedf : ¬ t.blocked = false := fun hh => by rw [hblockedtrue] at hh; cases hh
    have hofferk4 : (S.lastS os (endsSchedPath M os hw hos 4)).offer = [(0, 0)] := by
      rw [hofferk]; exact if_pos rfl
    have hoffer : (0, t.reg .rax) ∈ (S.lastS os (endsSchedPath M os hw hos 4)).offer := by
      rw [hofferk4, hrax0]; exact List.mem_cons_self
    have hpickA := schedPick_call_input (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hrax0 hblockedf
        hoffer
    have hinput0 : (M.simage p_ends).io.input 0 t.args = some 0 := by
      rw [hio]
      exact congrArg some (show t.args.getD 0 0 = 0 from
        hrdi (by rw [hrip2]; exact Nat.le_succ_of_le (Nat.le_refl 1)))
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 4)) =
        some [1, 1] := by
      rw [hpickA]
      show (match (M.simage p_ends).io.input 0 t.args with
        | some q => if (M.simage p_ends).decl.random q = [] then none
          else some ((M.simage p_ends).decl.random q)
        | none => none) = some [1, 1]
      rw [hinput0]
      show (if (M.simage p_ends).decl.random 0 = [] then none
        else some ((M.simage p_ends).decl.random 0)) = some [1, 1]
      rw [hrandom0]; rfl
    have hcallstep : S.SStep (M.simage p_ends).code os hw
        (S.lastS os (endsSchedPath M os hw hos 4)) (.call 0 (t.reg .rax) t.args 1 [])
        (S.callState os hw (S.lastS os (endsSchedPath M os hw hos 4)) 0 t 1 []) := by
      refine S.SStep.call ht0 hdonef hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hstops_ne (by rw [hrax0]; decide) t.args
      · intro hsp
        rw [hspawn_none (by rw [hrax0]; decide)] at hsp
        cases hsp
      · intro nb _
        simp only [hbuft, List.append_nil, List.length_nil]
        exact Nat.zero_le _
      · intro _
        exact ⟨hblockedtrue, hoffer⟩
      · have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22; omega
      · intro p hp; cases hp
      · obtain ⟨r0, ps0, hans0⟩ := hos.total 0 t.args
          (t.view (S.lastS os (endsSchedPath M os hw hos 4)).mem)
          (S.lastS os (endsSchedPath M os hw hos 4)).mapped
        have hps0 : ps0 = [] := os_ps_nil hos _ _ _ _ _ _ hans0
        subst hps0
        rw [hrax0]
        exact hos.inputsFree 0 t.args _ _ _ r0 1 [] []
          (by rw [← hio]; simp only [hinput0, Option.isSome_some]) hans0
          (by have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22; omega) (Or.inr rfl)
    obtain ⟨t'', ht''0, -, hripcall, hdonecall, -, -, -, -, -⟩ :=
      call_props hos hio honly ht0 (Or.inl hrax0) hcallstep
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_call_input hE hf ht hos hos0
      hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw (if_pos rfl) hinput0
      (hfale (Nat.le_refl 4)) hofferk4 hrax0 ht''0
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      exact hfa
    · intro t' ht'
      have htt' : t' = t'' := hth t' ht'
      subst htt'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hdonecall]
        exact decide_eq_false (by rw [hrax0]; decide)
      · rw [hripcall, hrip2]; decide
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    · rw [hoff, if_neg (by decide : ¬ (5 : Nat) = 4)]
  · subst hk
    have hrip3 : t.rip = 3 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRR .r12 .rax) := by
      rw [ends_code_table hf ht, hrip3]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRR (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 5)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 5 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 5))
            ((t.set .r12 (t.reg .rax)).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 5) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧ ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .r12 (t.reg .rax)).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 6; rw [hrip3]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    rw [hoff, hofferk, if_neg (by decide : ¬ (5 : Nat) = 4),
      if_neg (by decide : ¬ (6 : Nat) = 4)]
  · subst hk
    have hrip4 : t.rip = 4 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.movRI .rbx 1) := by
      rw [ends_code_table hf ht, hrip4]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 6)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 6 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 6))
            ((t.set .rbx 1).next))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 6) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧ ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = (t.set .rbx 1).next := hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 7; rw [hrip4]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    rw [hoff, hofferk, if_neg (by decide : ¬ (6 : Nat) = 4),
      if_neg (by decide : ¬ (7 : Nat) = 4)]
  · subst hk
    have hrip5 : t.rip = 5 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.cmp .rax .rbx) := by
      rw [ends_code_table hf ht, hrip5]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hpickA := schedPick_exec_cmp (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 7)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 7 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 7))
            ({ t.next with flags := S.cmpFlags (t.reg .rax) (t.reg .rbx) }))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 7) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧ ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
    obtain ⟨hr, hi, hst, hfa, hnotb, hoff, hth⟩ := endsSchedPath_succ_execState hE hf ht hos
      hos0 hhw hreached hinv0 ht0 hentryt hnotbadk hpickA hdraw hsteps_inc hfa_match hevnotbad
    refine ⟨hr, hi, ?_, ?_, ?_, hnotb, ?_, ?_⟩
    · rw [hst, hstepsk]; decide
    · intro hh; exact absurd hh (by decide)
    · intro _
      rw [hfa]; exact hfagt (by decide)
    · intro t' ht'
      have htt' : t' = { t.next with flags := S.cmpFlags (t.reg .rax) (t.reg .rbx) } :=
        hth t' ht'
      subst htt'
      refine ⟨hdonef, ?_, ?_, ?_⟩
      · show t.rip + 1 = stageRip 8; rw [hrip5]; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    rw [hoff, hofferk, if_neg (by decide : ¬ (7 : Nat) = 4),
      if_neg (by decide : ¬ (8 : Nat) = 4)]
  · subst hk
    have hrip6 : t.rip = 6 := hripk
    have hcode : (M.simage p_ends).code t.rip = some (.jcc .e 9) := by
      rw [ends_code_table hf ht, hrip6]; rfl
    have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
      rw [hcode]; intro hh; cases Option.some.inj hh
    have hrax1 : t.reg .rax = 1 :=
      (hr12c (by rw [hrip6]; decide) (by rw [hrip6]; decide)).symm.trans
        (har12 1 (hfagt (by decide)) (by rw [hrip6]; decide))
    have hrbx1 : t.reg .rbx = 1 := hrbxc (by rw [hrip6]; decide)
    have hcc : S.Cond.e.holds t.flags = true := by
      rw [hflags6c hrip6, hrax1, hrbx1]; rfl
    have hpickA := schedPick_exec_jcc_taken (privQ := 999) (privA := 0) (hw := hw) hos ht0 hdonef hcode hcc hcode_ne
    have hdraw : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos 8)) = none := by
      rw [hpickA]; rfl
    have hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
        (endsSchedPath M os hw hos 8 ++
          [(some (.exec 0 t.rip), execState (S.lastS os (endsSchedPath M os hw hos 8))
            ({ t with rip := 9 }))]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos 8) + 1 := by
      rw [stepsOfS_append]
      simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
        ↓reduceIte]
    have hfa_match : (match some (S.SEv.exec 0 t.rip) with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := rfl
    have hevnotbad : (S.SEv.exec 0 t.rip) ≠ .crash ∧ ∀ a v, (S.SEv.exec 0 t.rip) ≠ .fault a v :=
      by
        constructor
        · intro hh; cases hh
        · intro a v hh; cases hh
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
      · show (9 : Nat) = stageRip 9; rfl
      · intro hh; exact absurd hh (by decide)
      · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
    rw [hoff, hofferk, if_neg (by decide : ¬ (8 : Nat) = 4),
      if_neg (by decide : ¬ (9 : Nat) = 4)]

end Gabbro.Core.Goal.M1
