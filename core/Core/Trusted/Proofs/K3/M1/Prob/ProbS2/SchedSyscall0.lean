module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Sched
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Validity of the schedule's pick at a history satisfying the invariant of `p_ends`
  (assignment K3-W9) at a syscall with answer register `0`: the filled pick is waiting,
  a call, or an offer step of S from the last state.
-/

/-- The filled schedule pick at an invariant history at the input syscall. -/
theorem sched_pick_syscall0 {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (privA : Nat)
    {h : List S.SChoice} {t : S.Thread} {d : Nat}
    (ht0 : (S.lastS os h).threads 0 = some t)
    (hstopping : (S.lastS os h).stopping = [])
    (hd : Ref.Drawable (S.drawSF (M.simage p_ends) os
      (schedPick (M.simage p_ends) os hw hos 999 privA h)) d)
    (hbuf : t.buf = []) (hrip16 : t.rip ≤ 16)
    (hio : (M.simage p_ends).io = S.genericContract.io)
    (hstops_ne : ∀ {n : Nat}, n ≠ 8 → ∀ args, os.stops n args ≠ some 0)
    (hspawn_none : ∀ {n : Nat}, n ≠ 3 → ∀ args, os.spawn n args = none)
    (hblocks0 : os.blocks 0 t.args = true)
    (hrdi : 1 ≤ t.rip → t.reg .rdi = 0) (hrax8 : t.rip = 8 → t.reg .rax = 4)
    (hrax15 : t.rip = 15 → t.reg .rax = 1) (hrandom0 : (M.simage p_ends).decl.random 0 = [1, 1])
    (hdone_t : t.done = false) (hcode : (M.simage p_ends).code t.rip = some .syscall)
    (hrax0 : t.reg .rax = 0)
    :
    ((S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = none ∧
      (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 =
        S.lastS os h) ∨
    ∃ e, (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = some e ∧
      S.SStep (M.simage p_ends).code os hw (S.lastS os h) e
        (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 ∧
      ((∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
        e = .wait 0 ∨ (∃ n, e = .offer 0 n)) := by
  · have hrip2 : t.rip = 2 := by
      have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
          t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
          t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
          t.rip = 16 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · exact h
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · exfalso
        have h4 := hrax8 h
        omega
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
      · exfalso
        have h1 := hrax15 h
        omega
      · rw [ends_code_table hf ht, h] at hcode
        simp only [↓reduceIte, Option.some.injEq] at hcode
        cases hcode
    have hrdi0 : t.reg .rdi = 0 := hrdi (by omega)
    have hblocks : os.blocks (t.reg .rax) t.args = true := by
      rw [hrax0]
      exact hblocks0
    by_cases hblockedf : t.blocked = false
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.wait 0), ⟨fun j => if j = 0 then some { t with blocked := true }
            else (S.lastS os h).threads j, (S.lastS os h).mem, (S.lastS os h).durable,
            (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
            (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer, (S.lastS os h).hist, (S.lastS os h).stopping⟩) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0, hblockedf, ↓reduceIte]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.wait 0), ⟨fun j => if j = 0 then some { t with blocked := true }
            else (S.lastS os h).threads j, (S.lastS os h).mem, (S.lastS os h).durable,
            (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
            (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer, (S.lastS os h).hist, (S.lastS os h).stopping⟩) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.wait 0, by rw [hpickS], ?_, Or.inr (Or.inr (Or.inl rfl))⟩
      rw [hpickS]
      exact S.SStep.wait ht0 hdone_t hcode (by rw [hrax0]; exact hblocks0) hblockedf (by rw [hstopping]; exact List.not_mem_nil)
    · have hblockedtrue : t.blocked = true := by
        cases hb : t.blocked with
        | true => rfl
        | false => exact absurd hb hblockedf
      by_cases hoffer : (0, 0) ∈ (S.lastS os h).offer
      · have hinput0 : S.genericContract.io.input 0 t.args = some 0 := by
          have hgetd : t.args.getD 0 0 = 0 := hrdi0
          exact congrArg some hgetd
        have hinput : (M.simage p_ends).io.input 0 t.args = some 0 := by
          rw [hio]
          exact hinput0
        have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
            (some (.call 0 0 t.args
              (answerOf hos (S.lastS os h).hist 999 privA 0 t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []),
              S.callState os hw (S.lastS os h) 0 t
                (answerOf hos (S.lastS os h).hist 999 privA 0 t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) []) := by
          simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0, hblockedf, Bool.true_eq_false, hoffer,
            ↓reduceIte]
        have hdraw : S.drawS (M.simage p_ends)
            (schedPick (M.simage p_ends) os hw hos 999 privA h) = some [1, 1] := by
          rw [hpick]
          show (match (M.simage p_ends).io.input 0 t.args with
            | some q => if (M.simage p_ends).decl.random q = [] then none
              else some ((M.simage p_ends).decl.random q)
            | none => none) = some [1, 1]
          rw [hinput]
          show (if (M.simage p_ends).decl.random 0 = [] then none
            else some ((M.simage p_ends).decl.random 0)) = some [1, 1]
          rw [hrandom0]
          rfl
        have hdraw' : S.drawS (M.simage p_ends)
            (some (.call 0 0 t.args
              (answerOf hos (S.lastS os h).hist 999 privA 0 t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []),
              S.callState os hw (S.lastS os h) 0 t
                (answerOf hos (S.lastS os h).hist 999 privA 0 t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) []) = some [1, 1] := by
          rw [← hpick]
          exact hdraw
        cases hosf : os.freshRandom with
        | false =>
          have hans : os.answer (S.lastS os h).hist (t.reg .rax) t.args
              (t.view (S.lastS os h).mem) (S.lastS os h).mapped
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args
                (t.view (S.lastS os h).mem) (S.lastS os h).mapped) [] := by
            obtain ⟨r0, ps0, hans0⟩ := hos.total (S.lastS os h).hist 0 t.args
              (t.view (S.lastS os h).mem) (S.lastS os h).mapped
            have hps := os_ps_nil hos _ _ _ _ _ _ _ hans0
            subst hps
            have hgetd : t.args.getD 0 0 = 0 := hrdi0
            have hAns0 : answerOf hos (S.lastS os h).hist 999 privA 0 t.args
                (t.view (S.lastS os h).mem) (S.lastS os h).mapped = 0 := by
              simp only [answerOf, hgetd]
              rfl
            rw [hrax0, hAns0]
            exact hos.inputsFree (S.lastS os h).hist 0 t.args _ _ _ r0 0 [] []
              (by simp only [hinput0, Option.isSome_some]) hans0 (by omega)
              (fun p hp => absurd hp List.not_mem_nil) (Or.inr rfl)
          have hpickSf : S.pickSF (M.simage p_ends) os hw
              (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
              (some (.call 0 (t.reg .rax) t.args
                (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) []),
                S.callState os hw (S.lastS os h) 0 t
                  (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []) := by
            unfold S.pickSF
            rw [show S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none from by
              simp only [S.drawSF, hosf], hpick, hrax0]
          refine Or.inr ⟨.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) [], by rw [hpickSf, hrax0], ?_,
            Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
          rw [hpickSf]
          show S.SStep (M.simage p_ends).code os hw (S.lastS os h)
            (.call 0 (t.reg .rax) t.args
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) [])
            (S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) [])
          refine S.SStep.call ht0 hdone_t hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
          · exact hstops_ne (by omega) _
          · intro hsp
            rw [hspawn_none (by omega)] at hsp
            cases hsp
          · intro nb _
            simp only [hbuf, List.append_nil, List.length_nil]
            omega
          · intro _
            refine ⟨hblockedtrue, ?_⟩
            rw [hrax0]
            exact hoffer
          · exact hos.answerWord _ _ _ _ _ _ _ hans
          · intro p hp
            cases hp
          · exact hans
        | true =>
          have hd2 : d < 2 := (hd [1, 1] (by simp only [S.drawSF, hosf, hdraw])).1
          have hpickS : S.pickSF (M.simage p_ends) os hw
              (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
              (some (.call 0 0 t.args d []),
                S.callState os hw (S.lastS os h) 0 t d []) := by
            simp only [S.pickSF, S.drawSF, hosf, hpick, hdraw', S.fillSF, S.fillS, ht0]
          refine Or.inr ⟨.call 0 (t.reg .rax) t.args d [], by rw [hpickS, hrax0], ?_,
            Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
          rw [hpickS]
          show S.SStep (M.simage p_ends).code os hw (S.lastS os h)
            (.call 0 (t.reg .rax) t.args d []) (S.callState os hw (S.lastS os h) 0 t d [])
          refine S.SStep.call ht0 hdone_t hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
          · exact hstops_ne (by omega) _
          · intro hsp
            rw [hspawn_none (by omega)] at hsp
            cases hsp
          · intro nb _
            simp only [hbuf, List.append_nil, List.length_nil]
            omega
          · intro _
            refine ⟨hblockedtrue, ?_⟩
            rw [hrax0]
            exact hoffer
          · omega
          · intro p hp
            cases hp
          · obtain ⟨r0, ps0, hans0⟩ := hos.total (S.lastS os h).hist 0 t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped
            have hps0 : ps0 = [] := os_ps_nil hos _ _ _ _ _ _ _ hans0
            subst hps0
            rw [hrax0]
            exact hos.inputsFree (S.lastS os h).hist 0 t.args _ _ _ r0 d [] []
              (by simp only [hinput0, Option.isSome_some]) hans0
              (by omega) (fun p hp => absurd hp List.not_mem_nil) (Or.inr rfl)
      · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
            (some (.offer 0 (t.reg .rax)),
              { S.lastS os h with offer := (0, t.reg .rax) :: (S.lastS os h).offer }) := by
          simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0, hblockedf, Bool.true_eq_false, hoffer,
            ↓reduceIte]
        have hdraw0 : S.drawS (M.simage p_ends)
            (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
          rw [hpick]
          rfl
        have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
          Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
        have hpickS : S.pickSF (M.simage p_ends) os hw
            (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
            (some (.offer 0 (t.reg .rax)),
              { S.lastS os h with offer := (0, t.reg .rax) :: (S.lastS os h).offer }) := by
          unfold S.pickSF
          rw [hdfSched, hpick]
        refine Or.inr ⟨.offer 0 (t.reg .rax), by rw [hpickS], ?_, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))⟩
        rw [hpickS]
        exact S.SStep.outsideOffer ht0 hdone_t hcode (by rw [hrax0]; exact hblocks0) (by rw [hstopping]; exact List.not_mem_nil)
end Gabbro.Core.Goal.M1
