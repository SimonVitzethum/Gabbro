module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.NV437.NV437

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The only drawn answer of the schedule for `p_ends` is the fair coin `[1, 1]` at
  the input call (assignment K3-W9, for NV:437).
-/

/-- The schedule's pick at an untaken `jcc`. -/
theorem schedPick_exec_jcc_next {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    {cc : S.Cond} {k : Nat} (hcode : img.code t.rip = some (.jcc cc k))
    (hcc : ¬ cc.holds t.flags = true) (hcode_ne : ¬ img.code t.rip = some .syscall) :
    schedPick img os hw hos privQ privA h =
      (some (.exec 0 t.rip), execState (S.lastS os h) t.next) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hcode_ne, hcode]
  simp only [hcc, Bool.false_eq_true, ↓reduceIte]

/-- If the schedule's pick at a history draws, the weights are the fair coin. -/
theorem schedPick_drawS_some {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) {h : List S.SChoice} {ws : List Nat}
    (hdraw : S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 0 h) = some ws) :
    ws = [1, 1] := by
  have hio : (M.simage p_ends).io = S.genericContract.io :=
    (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
  cases ht0 : (S.lastS os h).threads 0 with
  | none =>
      have hpickA : schedPick (M.simage p_ends) os hw hos 999 0 h =
          (none, S.lastS os h) := by
        simp only [schedPick, ht0]
      have h0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
        rw [hpickA]; rfl
      rw [h0] at hdraw
      cases hdraw
  | some t =>
      cases hdone : t.done with
      | true =>
          have hpickA : schedPick (M.simage p_ends) os hw hos 999 0 h =
              (none, S.lastS os h) := by
            simp only [schedPick, ht0, hdone, ↓reduceIte]
          have h0 : S.drawS (M.simage p_ends)
              (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
            rw [hpickA]; rfl
          rw [h0] at hdraw
          cases hdraw
      | false =>
          by_cases hcode : (M.simage p_ends).code t.rip = some .syscall
          · by_cases hrax0 : t.reg .rax = 0
            · by_cases hblockedf : t.blocked = false
              · have hpickA := schedPick_wait (privQ := 999) (privA := 0) (hw := hw) hos ht0
                  hdone hcode hrax0 hblockedf
                have h0 : S.drawS (M.simage p_ends)
                    (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                  rw [hpickA]; rfl
                rw [h0] at hdraw
                cases hdraw
              · by_cases hoffer : (0, t.reg .rax) ∈ (S.lastS os h).offer
                · have hpickA := schedPick_call_input (privQ := 999) (privA := 0) (hw := hw)
                    hos ht0 hdone hcode hrax0 hblockedf hoffer
                  have hdraw0 : S.drawS (M.simage p_ends)
                      (schedPick (M.simage p_ends) os hw hos 999 0 h) =
                      (match (M.simage p_ends).io.input 0 t.args with
                       | some q => if (M.simage p_ends).decl.random q = [] then none
                         else some ((M.simage p_ends).decl.random q)
                       | none => none) := by
                    simp only [hpickA, S.drawS]
                    rfl
                  rw [hdraw0] at hdraw
                  cases hinput : (M.simage p_ends).io.input 0 t.args with
                  | none =>
                      rw [hinput] at hdraw
                      cases hdraw
                  | some q =>
                      rw [hinput] at hdraw
                      by_cases hq0 : q = 0
                      · subst hq0
                        have hrq : (M.simage p_ends).decl.random 0 = [1, 1] := pEnds_decl.2
                        simp only [hrq, ↓reduceIte] at hdraw
                        injection hdraw with hws'
                        exact hws'.symm
                      · have hrq : (M.simage p_ends).decl.random q =
                            if q = 0 then [1, 1] else [] :=
                          ends_random_decl hf q
                        simp only [hrq, hq0, ↓reduceIte] at hdraw
                        cases hdraw
                · have hpickA := schedPick_offer (privQ := 999) (privA := 0) (hw := hw) hos
                    ht0 hdone hcode hrax0 hblockedf hoffer
                  have h0 : S.drawS (M.simage p_ends)
                      (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                    rw [hpickA]; rfl
                  rw [h0] at hdraw
                  cases hdraw
            · have hpickA := schedPick_call_other (privQ := 999) (privA := 0) (hw := hw) hos
                ht0 hdone hcode hrax0
              have hinput : (M.simage p_ends).io.input (t.reg .rax) t.args = none := by
                rw [hio]; exact if_neg hrax0
              have hdraw0 : S.drawS (M.simage p_ends)
                  (schedPick (M.simage p_ends) os hw hos 999 0 h) =
                  (match (M.simage p_ends).io.input (t.reg .rax) t.args with
                   | some q => if (M.simage p_ends).decl.random q = [] then none
                     else some ((M.simage p_ends).decl.random q)
                   | none => none) := by
                simp only [hpickA, S.drawS]
                rfl
              rw [hdraw0, hinput] at hdraw
              cases hdraw
          · cases hc : (M.simage p_ends).code t.rip with
            | none =>
                have hpickA : schedPick (M.simage p_ends) os hw hos 999 0 h =
                    (none, S.lastS os h) := by
                  simp only [schedPick, ht0, hdone, Bool.false_eq_true, ↓reduceIte]
                  rw [if_neg hcode, hc]
                have h0 : S.drawS (M.simage p_ends)
                    (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                  rw [hpickA]; rfl
                rw [h0] at hdraw
                cases hdraw
            | some i =>
                cases i with
                | movRI d n =>
                    have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw)
                      hos ht0 hdone hc hcode
                    have h0 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                      rw [hpickA]; rfl
                    rw [h0] at hdraw
                    cases hdraw
                | movRR d q =>
                    have hpickA := schedPick_exec_movRR (privQ := 999) (privA := 0) (hw := hw)
                      hos ht0 hdone hc hcode
                    have h0 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                      rw [hpickA]; rfl
                    rw [h0] at hdraw
                    cases hdraw
                | alu o d q =>
                    have hpickA : schedPick (M.simage p_ends) os hw hos 999 0 h =
                        (some (.exec 0 t.rip), execState (S.lastS os h)
                          ({ (t.set d (o.eval (t.reg d) (t.reg q))).next with
                            flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg d)
                              (t.reg q) })) := by
                      simp only [schedPick, ht0, hdone, Bool.false_eq_true, ↓reduceIte]
                      rw [if_neg hcode, hc]
                    have h0 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                      rw [hpickA]; rfl
                    rw [h0] at hdraw
                    cases hdraw
                | cmp a b =>
                    have hpickA := schedPick_exec_cmp (privQ := 999) (privA := 0) (hw := hw)
                      hos ht0 hdone hc hcode
                    have h0 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                      rw [hpickA]; rfl
                    rw [h0] at hdraw
                    cases hdraw
                | jmp k =>
                    have hpickA := schedPick_exec_jmp (privQ := 999) (privA := 0) (hw := hw)
                      hos ht0 hdone hc hcode
                    have h0 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                      rw [hpickA]; rfl
                    rw [h0] at hdraw
                    cases hdraw
                | jcc cc k =>
                    by_cases hcc : cc.holds t.flags = true
                    · have hpickA := schedPick_exec_jcc_taken (privQ := 999) (privA := 0)
                        (hw := hw) hos ht0 hdone hc hcc hcode
                      have h0 : S.drawS (M.simage p_ends)
                          (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                        rw [hpickA]; rfl
                      rw [h0] at hdraw
                      cases hdraw
                    · have hpickA := schedPick_exec_jcc_next (privQ := 999) (privA := 0)
                        (hw := hw) hos ht0 hdone hc hcc hcode
                      have h0 : S.drawS (M.simage p_ends)
                          (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                        rw [hpickA]; rfl
                      rw [h0] at hdraw
                      cases hdraw
                | _ =>
                    have hpickA : schedPick (M.simage p_ends) os hw hos 999 0 h =
                        (none, S.lastS os h) := by
                      simp only [schedPick, ht0, hdone, Bool.false_eq_true, ↓reduceIte]
                      rw [if_neg hcode, hc]
                    have h0 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) os hw hos 999 0 h) = none := by
                      rw [hpickA]; rfl
                    rw [h0] at hdraw
                    cases hdraw

end Gabbro.Core.Goal.M1
