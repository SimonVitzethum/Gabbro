module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Sched
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Validity of the schedule's pick at a history satisfying the invariant of `p_ends`
  (assignment K3-W9) at an executed register instruction: the filled pick is the executed
  step of S from the last state.
-/

/-- The filled schedule pick at an invariant history at an executed instruction. -/
theorem sched_pick_exec {M : CodeModel} {os : S.Os} {hw : S.SHw}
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
    (hdone_t : t.done = false) (hcode : ¬ (M.simage p_ends).code t.rip = some .syscall)
    (hblockedf : t.blocked = false)
    :
    ((S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = none ∧
      (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 =
        S.lastS os h) ∨
    ∃ e, (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = some e ∧
      S.SStep (M.simage p_ends).code os hw (S.lastS os h) e
        (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 ∧
      ((∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
        e = .wait 0 ∨ (∃ n, e = .offer 0 n)) := by
  · have hlt : t.rip < endsTemplate.length := by
      rw [endsTemplate_length]
      omega
    obtain ⟨i, hi⟩ : ∃ i, (M.simage p_ends).code t.rip = some i :=
      ⟨(endsTemplate[t.rip]'hlt).1, by
        rw [ends_image_code hf ht]
        simp only [List.getElem?_eq_getElem hlt, Option.map_some]⟩
    have hregi : RegInstr i := by
      apply endsTemplate_kind
      rw [ends_image_code hf ht] at hi
      cases hget : endsTemplate[t.rip]? with
      | none =>
          simp only [hget, Option.map_none] at hi
          cases hi
      | some x =>
          simp only [hget, Option.map_some, Option.some.injEq] at hi
          rw [← hi]
          exact List.mem_map.mpr ⟨x, List.mem_iff_getElem?.2 ⟨t.rip, hget⟩, rfl⟩
    rcases hregi with ⟨dr, n, hn, rfl⟩ | ⟨dr, q, rfl⟩ | ⟨o, dr, q, rfl⟩ | ⟨a, b, rfl⟩ |
      ⟨k, rfl⟩ | ⟨cc, k, rfl⟩ | rfl
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set dr n).next)) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true,
          ↓reduceIte]
        rw [if_neg hcode]
        simp only [hi]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set dr n).next)) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
      rw [hpickS]
      show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
        (execState (S.lastS os h) ((t.set dr n).next))
      refine S.SStep.exec ht0 hdone_t hblockedf hi
        (regInstr_encodable (Or.inl ⟨dr, n, hn, rfl⟩)) (S.Exec.movRI dr n) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
      · intro nb _
        simp only [S.Thread.next, S.Thread.set, hbuf, List.length_nil]
        omega
      · intro hf
        cases hf
      · intro o r ho
        rcases ho with h1 | h1 <;> cases h1
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set dr (t.reg q)).next)) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true,
          ↓reduceIte]
        rw [if_neg hcode]
        simp only [hi]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set dr (t.reg q)).next)) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
      rw [hpickS]
      show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
        (execState (S.lastS os h) ((t.set dr (t.reg q)).next))
      refine S.SStep.exec ht0 hdone_t hblockedf hi
        (regInstr_encodable (Or.inr (Or.inl ⟨dr, q, rfl⟩))) (S.Exec.movRR dr q) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
      · intro nb _
        simp only [S.Thread.next, S.Thread.set, hbuf, List.length_nil]
        omega
      · intro hf
        cases hf
      · intro o r ho
        rcases ho with h1 | h1 <;> cases h1
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.exec 0 t.rip), execState (S.lastS os h)
            ({ (t.set dr (o.eval (t.reg dr) (t.reg q))).next with
              flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg dr) (t.reg q) })) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true,
          ↓reduceIte]
        rw [if_neg hcode]
        simp only [hi]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.exec 0 t.rip), execState (S.lastS os h)
            ({ (t.set dr (o.eval (t.reg dr) (t.reg q))).next with
              flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg dr) (t.reg q) })) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
      rw [hpickS]
      show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
        (execState (S.lastS os h)
          ({ (t.set dr (o.eval (t.reg dr) (t.reg q))).next with
            flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg dr) (t.reg q) }))
      refine S.SStep.exec ht0 hdone_t hblockedf hi
        (regInstr_encodable (Or.inr (Or.inr (Or.inl ⟨o, dr, q, rfl⟩))))
        (S.Exec.alu o dr q) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
      · intro nb _
        simp only [S.Thread.next, S.Thread.set, hbuf, List.length_nil]
        omega
      · intro hf
        cases hf
      · intro o' r ho
        rcases ho with h1 | h1 <;> cases h1
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.exec 0 t.rip), execState (S.lastS os h)
            ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) })) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true,
          ↓reduceIte]
        rw [if_neg hcode]
        simp only [hi]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.exec 0 t.rip), execState (S.lastS os h)
            ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) })) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
      rw [hpickS]
      show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
        (execState (S.lastS os h)
          ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) }))
      refine S.SStep.exec ht0 hdone_t hblockedf hi
        (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))))
        (S.Exec.cmp a b) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
      · intro nb _
        simp only [S.Thread.next, hbuf, List.length_nil]
        omega
      · intro hf
        cases hf
      · intro o r ho
        rcases ho with h1 | h1 <;> cases h1
    · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
        simp only [schedPick, ht0, hdone_t, Bool.false_eq_true,
          ↓reduceIte]
        rw [if_neg hcode]
        simp only [hi]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
      rw [hpickS]
      show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
        (execState (S.lastS os h) ({ t with rip := k }))
      refine S.SStep.exec ht0 hdone_t hblockedf hi
        (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))))
        (S.Exec.jmp k) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
      · intro nb _
        simp only [hbuf, List.length_nil]
        omega
      · intro hf
        cases hf
      · intro o r ho
        rcases ho with h1 | h1 <;> cases h1
    · by_cases hcc : cc.holds t.flags = true
      · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
            (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
          simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcc,
            ↓reduceIte]
          rw [if_neg hcode]
          simp only [hi, hcc, ↓reduceIte]
        have hdraw0 : S.drawS (M.simage p_ends)
            (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
          rw [hpick]
          rfl
        have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
          Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
        have hpickS : S.pickSF (M.simage p_ends) os hw
            (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
            (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
          unfold S.pickSF
          rw [hdfSched, hpick]
        refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
        rw [hpickS]
        show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
          (execState (S.lastS os h) ({ t with rip := k }))
        refine S.SStep.exec ht0 hdone_t hblockedf hi
          (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cc, k, rfl⟩)))))))
          (S.Exec.jccTaken cc k hcc) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
        · intro nb _
          simp only [hbuf, List.length_nil]
          omega
        · intro hf
          cases hf
        · intro o r ho
          rcases ho with h1 | h1 <;> cases h1
      · have hccf : cc.holds t.flags = false := by
          cases hh : cc.holds t.flags with
          | false => rfl
          | true => exact absurd hh hcc
        have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
            (some (.exec 0 t.rip), execState (S.lastS os h) t.next) := by
          simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hccf,
            ↓reduceIte]
          rw [if_neg hcode]
          simp only [hi, hccf, Bool.false_eq_true, ↓reduceIte]
        have hdraw0 : S.drawS (M.simage p_ends)
            (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
          rw [hpick]
          rfl
        have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
          Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
        have hpickS : S.pickSF (M.simage p_ends) os hw
            (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
            (some (.exec 0 t.rip), execState (S.lastS os h) t.next) := by
          unfold S.pickSF
          rw [hdfSched, hpick]
        refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
        rw [hpickS]
        show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
          (execState (S.lastS os h) t.next)
        refine S.SStep.exec ht0 hdone_t hblockedf hi
          (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cc, k, rfl⟩)))))))
          (S.Exec.jccNext cc k hccf) ?_ ?_ ?_ (by rw [hstopping]; exact List.not_mem_nil)
        · intro nb _
          simp only [S.Thread.next, hbuf, List.length_nil]
          omega
        · intro hf
          cases hf
        · intro o r ho
          rcases ho with h1 | h1 <;> cases h1
    · exact absurd hi hcode
end Gabbro.Core.Goal.M1
