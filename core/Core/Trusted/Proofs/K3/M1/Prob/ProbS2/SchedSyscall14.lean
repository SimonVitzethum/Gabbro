module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Sched
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Validity of the schedule's pick at a history satisfying the invariant of `p_ends`
  (assignment K3-W9) at a syscall whose answer register is `1` or `4`: the filled pick is
  the call step of S from the last state.
-/

/-- The filled schedule pick at an invariant history at the sending syscall. -/
theorem sched_pick_syscall1 {M : CodeModel} {os : S.Os} {hw : S.SHw}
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
    (hdone_t : t.done = false) (hcode : (M.simage p_ends).code t.rip = some .syscall)
    (hrax0 : ¬ t.reg .rax = 0) (hrax : t.reg .rax = 1)
    :
    ((S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = none ∧
      (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 =
        S.lastS os h) ∨
    ∃ e, (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = some e ∧
      S.SStep (M.simage p_ends).code os hw (S.lastS os h) e
        (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 ∧
      ((∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
        e = .wait 0 ∨ (∃ n, e = .offer 0 n)) := by
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) []),
            S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0,
          ↓reduceIte]
      have hinputnone : (M.simage p_ends).io.input (t.reg .rax) t.args = none := by
        rw [hio, hrax]
        rfl
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        show (match (M.simage p_ends).io.input (t.reg .rax) t.args with
          | some q => if (M.simage p_ends).decl.random q = [] then none
            else some ((M.simage p_ends).decl.random q)
          | none => none) = none
        simp only [hinputnone]
      have hans : os.answer (S.lastS os h).hist (t.reg .rax) t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped
          (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
            (S.lastS os h).mapped) [] := by
        have hspec := Classical.choose_spec
          (hos.total (S.lastS os h).hist (t.reg .rax) t.args (t.view (S.lastS os h).mem)
            (S.lastS os h).mapped)
        obtain ⟨ps0, hans0⟩ := hspec
        have hps := os_ps_nil hos _ _ _ _ _ _ _ hans0
        subst hps
        simpa only [answerOf, hrax0, ↓reduceIte] using hans0
      have hdraw0' : S.drawS (M.simage p_ends)
          (some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) []),
            S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []) = none := by
        rw [← hpick]
        exact hdraw0
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) []),
            S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.call 0 (t.reg .rax) t.args
        (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped) [], by rw [hpickS], ?_,
        Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
      rw [hpickS]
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
      · intro hb
        have hblockf : os.blocks (t.reg .rax) t.args = false := by
          rw [hos.blocksAgree, hrax]
          rfl
        rw [hblockf] at hb
        cases hb
      · exact hos.answerWord _ _ _ _ _ _ _ hans
      · intro p hp
        cases hp
      · exact hans

/-- The filled schedule pick at an invariant history at the exit syscall. -/
theorem sched_pick_syscall4 {M : CodeModel} {os : S.Os} {hw : S.SHw}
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
    (hdone_t : t.done = false) (hcode : (M.simage p_ends).code t.rip = some .syscall)
    (hrax0 : ¬ t.reg .rax = 0) (hrax : t.reg .rax = 4)
    :
    ((S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = none ∧
      (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 =
        S.lastS os h) ∨
    ∃ e, (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = some e ∧
      S.SStep (M.simage p_ends).code os hw (S.lastS os h) e
        (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 ∧
      ((∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
        e = .wait 0 ∨ (∃ n, e = .offer 0 n)) := by
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) []),
            S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0,
          ↓reduceIte]
      have hinputnone : (M.simage p_ends).io.input (t.reg .rax) t.args = none := by
        rw [hio, hrax]
        rfl
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        show (match (M.simage p_ends).io.input (t.reg .rax) t.args with
          | some q => if (M.simage p_ends).decl.random q = [] then none
            else some ((M.simage p_ends).decl.random q)
          | none => none) = none
        simp only [hinputnone]
      have hans : os.answer (S.lastS os h).hist (t.reg .rax) t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped
          (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
            (S.lastS os h).mapped) [] := by
        have hspec := Classical.choose_spec
          (hos.total (S.lastS os h).hist (t.reg .rax) t.args (t.view (S.lastS os h).mem)
            (S.lastS os h).mapped)
        obtain ⟨ps0, hans0⟩ := hspec
        have hps := os_ps_nil hos _ _ _ _ _ _ _ hans0
        subst hps
        simpa only [answerOf, hrax0, ↓reduceIte] using hans0
      have hdraw0' : S.drawS (M.simage p_ends)
          (some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) []),
            S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []) = none := by
        rw [← hpick]
        exact hdraw0
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.call 0 (t.reg .rax) t.args
            (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
              (S.lastS os h).mapped) []),
            S.callState os hw (S.lastS os h) 0 t
              (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) []) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.call 0 (t.reg .rax) t.args
        (answerOf hos (S.lastS os h).hist 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped) [], by rw [hpickS], ?_,
        Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
      rw [hpickS]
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
      · intro hb
        have hblockf : os.blocks (t.reg .rax) t.args = false := by
          rw [hos.blocksAgree, hrax]
          rfl
        rw [hblockf] at hb
        cases hb
      · exact hos.answerWord _ _ _ _ _ _ _ hans
      · intro p hp
        cases hp
      · exact hans
end Gabbro.Core.Goal.M1
