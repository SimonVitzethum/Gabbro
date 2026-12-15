module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.Sched

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Validity of the schedule's pick at a history satisfying the invariant of `p_ends`
  (assignment K3-W9): the filled pick is waiting, or a step of S from the last state.
-/

/-- The filled schedule pick at an invariant history is a step or a wait. -/
theorem sched_pick_step {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hhw : M.hwOkS p_ends hw) (privA : Nat)
    (hprivA : privA < 2 ^ 64)
    {h : List S.SChoice} (hinv : endsInv (S.lastS os h)) (d : Nat)
    (hd : Ref.Drawable (S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 privA h)) d) :
    ((S.pickS (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = none ∧
      (S.pickS (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 =
        S.lastS os h) ∨
    ∃ e, (S.pickS (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = some e ∧
      S.SStep (M.simage p_ends).code os hw (S.lastS os h) e
        (S.pickS (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 ∧
      ((∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
        e = .wait 0 ∨ (∃ n, e = .offer 0 n)) := by
  obtain ⟨honly, ⟨t, ht0⟩, hinvt⟩ := hinv
  obtain ⟨hentry, hbuf, hrip16, hblocked, hdone, hrdi, hrax2, hrax8, hrax15, hr12, hraxlt,
    hrbx, hflags6, hloop⟩ := hinvt t ht0
  have hio : (M.simage p_ends).io = S.genericContract.io := by
    have h := (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
    exact h
  have hrandom0 : (M.simage p_ends).decl.random 0 = [1, 1] := pEnds_decl.2
  have hdonef_of : ∀ {c : Nat}, t.rip ≠ 9 → t.done = false := by
    intro c hc
    cases hd : t.done with
    | false => rfl
    | true => exact absurd (hdone hd) hc
  have hsys := ends_syscall_rax hf ht hrax2 hrax8 hrax15 hrip16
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
  have hblocks0 : os.blocks 0 t.args = true := by
    rw [hos.blocksAgree]
    rfl
  cases hdone_t : t.done with
  | true =>
      have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
          (none, S.lastS os h) := by
        simp only [schedPick, ht0, hdone_t, ↓reduceIte]
      have hdraw0 : S.drawS (M.simage p_ends)
          (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
        rw [hpick]
        rfl
      have hpickS : S.pickS (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (none, S.lastS os h) := by
        simp only [S.pickS, hpick, hdraw0] <;> rfl
      exact Or.inl ⟨by rw [hpickS], by rw [hpickS]⟩
  | false =>
      by_cases hcode : (M.simage p_ends).code t.rip = some .syscall
      · by_cases hrax0 : t.reg .rax = 0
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
                  (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer⟩) := by
              simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0, hblockedf, ↓reduceIte]
            have hdraw0 : S.drawS (M.simage p_ends)
                (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
              rw [hpick]
              rfl
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.wait 0), ⟨fun j => if j = 0 then some { t with blocked := true }
                  else (S.lastS os h).threads j, (S.lastS os h).mem, (S.lastS os h).durable,
                  (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
                  (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer⟩) := by
              simp only [S.pickS, hpick, hdraw0] <;> rfl
            refine Or.inr ⟨.wait 0, by rw [hpickS], ?_, Or.inr (Or.inr (Or.inl rfl))⟩
            rw [hpickS]
            exact S.SStep.wait ht0 hdone_t hcode (by rw [hrax0]; exact hblocks0) hblockedf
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
                    (answerOf hos 999 privA 0 t.args (t.view (S.lastS os h).mem)
                      (S.lastS os h).mapped) []),
                    S.callState os hw (S.lastS os h) 0 t
                      (answerOf hos 999 privA 0 t.args (t.view (S.lastS os h).mem)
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
              have hd2 : d < 2 := (hd _ hdraw).1
              have hdraw' : S.drawS (M.simage p_ends)
                  (some (.call 0 0 t.args
                    (answerOf hos 999 privA 0 t.args (t.view (S.lastS os h).mem)
                      (S.lastS os h).mapped) []),
                    S.callState os hw (S.lastS os h) 0 t
                      (answerOf hos 999 privA 0 t.args (t.view (S.lastS os h).mem)
                        (S.lastS os h).mapped) []) = some [1, 1] := by
                rw [← hpick]
                exact hdraw
              have hpickS : S.pickS (M.simage p_ends) os hw
                  (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                  (some (.call 0 0 t.args d []),
                    S.callState os hw (S.lastS os h) 0 t d []) := by
                simp only [S.pickS, hpick, hdraw', S.fillS, ht0]
              refine Or.inr ⟨.call 0 (t.reg .rax) t.args d [], by rw [hpickS, hrax0], ?_,
                Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
              rw [hpickS]
              show S.SStep (M.simage p_ends).code os hw (S.lastS os h)
                (.call 0 (t.reg .rax) t.args d []) (S.callState os hw (S.lastS os h) 0 t d [])
              refine S.SStep.call ht0 hdone_t hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
              · obtain ⟨r0, ps0, hans0⟩ := hos.total 0 t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped
                have hps0 : ps0 = [] := os_ps_nil hos _ _ _ _ _ _ hans0
                subst hps0
                rw [hrax0]
                exact hos.inputsFree 0 t.args _ _ _ r0 d [] []
                  (by simp only [hinput0, Option.isSome_some]) hans0
                  (by omega) (Or.inr rfl)
            · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
                  (some (.offer 0 (t.reg .rax)),
                    { S.lastS os h with offer := (0, t.reg .rax) :: (S.lastS os h).offer }) := by
                simp only [schedPick, ht0, hdone_t, Bool.false_eq_true, hcode, hrax0, hblockedf, Bool.true_eq_false, hoffer,
                  ↓reduceIte]
              have hdraw0 : S.drawS (M.simage p_ends)
                  (schedPick (M.simage p_ends) os hw hos 999 privA h) = none := by
                rw [hpick]
                rfl
              have hpickS : S.pickS (M.simage p_ends) os hw
                  (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                  (some (.offer 0 (t.reg .rax)),
                    { S.lastS os h with offer := (0, t.reg .rax) :: (S.lastS os h).offer }) := by
                simp only [S.pickS, hpick, hdraw0] <;> rfl
              refine Or.inr ⟨.offer 0 (t.reg .rax), by rw [hpickS], ?_, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))⟩
              rw [hpickS]
              exact S.SStep.outsideOffer ht0 hdone_t hcode (by rw [hrax0]; exact hblocks0)
        · rcases hsys hcode with hrax | hrax | hrax
          · exact absurd hrax hrax0
          · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
                (some (.call 0 (t.reg .rax) t.args
                  (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []),
                  S.callState os hw (S.lastS os h) 0 t
                    (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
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
            have hans : os.answer (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped
                (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) [] := by
              have hspec := Classical.choose_spec
                (hos.total (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped)
              obtain ⟨ps0, hans0⟩ := hspec
              have hps := os_ps_nil hos _ _ _ _ _ _ hans0
              subst hps
              simpa only [answerOf, hrax0, ↓reduceIte] using hans0
            have hdraw0' : S.drawS (M.simage p_ends)
                (some (.call 0 (t.reg .rax) t.args
                  (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []),
                  S.callState os hw (S.lastS os h) 0 t
                    (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                      (S.lastS os h).mapped) []) = none := by
              rw [← hpick]
              exact hdraw0
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.call 0 (t.reg .rax) t.args
                  (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []),
                  S.callState os hw (S.lastS os h) 0 t
                    (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                      (S.lastS os h).mapped) []) := by
              simp only [S.pickS, hpick, hdraw0'] <;> rfl
            refine Or.inr ⟨.call 0 (t.reg .rax) t.args
              (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) [], by rw [hpickS], ?_,
              Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h)
              (.call 0 (t.reg .rax) t.args
                (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) [])
              (S.callState os hw (S.lastS os h) 0 t
                (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) [])
            refine S.SStep.call ht0 hdone_t hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
            · exact hos.answerWord _ _ _ _ _ _ hans
            · intro p hp
              cases hp
            · exact hans
          · have hpick : schedPick (M.simage p_ends) os hw hos 999 privA h =
                (some (.call 0 (t.reg .rax) t.args
                  (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []),
                  S.callState os hw (S.lastS os h) 0 t
                    (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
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
            have hans : os.answer (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped
                (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) [] := by
              have hspec := Classical.choose_spec
                (hos.total (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped)
              obtain ⟨ps0, hans0⟩ := hspec
              have hps := os_ps_nil hos _ _ _ _ _ _ hans0
              subst hps
              simpa only [answerOf, hrax0, ↓reduceIte] using hans0
            have hdraw0' : S.drawS (M.simage p_ends)
                (some (.call 0 (t.reg .rax) t.args
                  (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []),
                  S.callState os hw (S.lastS os h) 0 t
                    (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                      (S.lastS os h).mapped) []) = none := by
              rw [← hpick]
              exact hdraw0
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.call 0 (t.reg .rax) t.args
                  (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                    (S.lastS os h).mapped) []),
                  S.callState os hw (S.lastS os h) 0 t
                    (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                      (S.lastS os h).mapped) []) := by
              simp only [S.pickS, hpick, hdraw0'] <;> rfl
            refine Or.inr ⟨.call 0 (t.reg .rax) t.args
              (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                (S.lastS os h).mapped) [], by rw [hpickS], ?_,
              Or.inr (Or.inl ⟨0, _, _, _, _, rfl⟩)⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h)
              (.call 0 (t.reg .rax) t.args
                (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) [])
              (S.callState os hw (S.lastS os h) 0 t
                (answerOf hos 999 privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
                  (S.lastS os h).mapped) [])
            refine S.SStep.call ht0 hdone_t hcode ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
            · exact hos.answerWord _ _ _ _ _ _ hans
            · intro p hp
              cases hp
            · exact hans
      · by_cases hblockedf : t.blocked = false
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
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set dr n).next)) := by
              simp only [S.pickS, hpick, hdraw0] <;> rfl
            refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
              (execState (S.lastS os h) ((t.set dr n).next))
            refine S.SStep.exec ht0 hdone_t hblockedf hi
              (regInstr_encodable (Or.inl ⟨dr, n, hn, rfl⟩)) (S.Exec.movRI dr n) ?_ ?_ ?_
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
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set dr (t.reg q)).next)) := by
              simp only [S.pickS, hpick, hdraw0] <;> rfl
            refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
              (execState (S.lastS os h) ((t.set dr (t.reg q)).next))
            refine S.SStep.exec ht0 hdone_t hblockedf hi
              (regInstr_encodable (Or.inr (Or.inl ⟨dr, q, rfl⟩))) (S.Exec.movRR dr q) ?_ ?_ ?_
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
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.exec 0 t.rip), execState (S.lastS os h)
                  ({ (t.set dr (o.eval (t.reg dr) (t.reg q))).next with
                    flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg dr) (t.reg q) })) := by
              simp only [S.pickS, hpick, hdraw0] <;> rfl
            refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
              (execState (S.lastS os h)
                ({ (t.set dr (o.eval (t.reg dr) (t.reg q))).next with
                  flags := S.aluFlags (hw.imulFlags t.flags) o (t.reg dr) (t.reg q) }))
            refine S.SStep.exec ht0 hdone_t hblockedf hi
              (regInstr_encodable (Or.inr (Or.inr (Or.inl ⟨o, dr, q, rfl⟩))))
              (S.Exec.alu o dr q) ?_ ?_ ?_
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
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.exec 0 t.rip), execState (S.lastS os h)
                  ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) })) := by
              simp only [S.pickS, hpick, hdraw0] <;> rfl
            refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
              (execState (S.lastS os h)
                ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) }))
            refine S.SStep.exec ht0 hdone_t hblockedf hi
              (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))))
              (S.Exec.cmp a b) ?_ ?_ ?_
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
            have hpickS : S.pickS (M.simage p_ends) os hw
                (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
              simp only [S.pickS, hpick, hdraw0] <;> rfl
            refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
            rw [hpickS]
            show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
              (execState (S.lastS os h) ({ t with rip := k }))
            refine S.SStep.exec ht0 hdone_t hblockedf hi
              (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))))
              (S.Exec.jmp k) ?_ ?_ ?_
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
              have hpickS : S.pickS (M.simage p_ends) os hw
                  (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                  (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
                simp only [S.pickS, hpick, hdraw0] <;> rfl
              refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
              rw [hpickS]
              show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
                (execState (S.lastS os h) ({ t with rip := k }))
              refine S.SStep.exec ht0 hdone_t hblockedf hi
                (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cc, k, rfl⟩)))))))
                (S.Exec.jccTaken cc k hcc) ?_ ?_ ?_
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
              have hpickS : S.pickS (M.simage p_ends) os hw
                  (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
                  (some (.exec 0 t.rip), execState (S.lastS os h) t.next) := by
                simp only [S.pickS, hpick, hdraw0] <;> rfl
              refine Or.inr ⟨.exec 0 t.rip, by rw [hpickS], ?_, Or.inl ⟨0, _, rfl⟩⟩
              rw [hpickS]
              show S.SStep (M.simage p_ends).code os hw (S.lastS os h) (.exec 0 t.rip)
                (execState (S.lastS os h) t.next)
              refine S.SStep.exec ht0 hdone_t hblockedf hi
                (regInstr_encodable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cc, k, rfl⟩)))))))
                (S.Exec.jccNext cc k hccf) ?_ ?_ ?_
              · intro nb _
                simp only [S.Thread.next, hbuf, List.length_nil]
                omega
              · intro hf
                cases hf
              · intro o r ho
                rcases ho with h1 | h1 <;> cases h1
          · exact absurd hi hcode
        · exfalso
          have hblockedtrue : t.blocked = true := by
            cases hb : t.blocked with
            | true => rfl
            | false => exact absurd hb hblockedf
          have h2 := hblocked hblockedtrue
          have hc : (M.simage p_ends).code t.rip = some .syscall := by
            rw [ends_code_table hf ht, h2]
            rfl
          exact hcode hc
