module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.SchedSyscall0
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.SchedSyscall14
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.SchedExec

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
    (hd : Ref.Drawable (S.drawSF (M.simage p_ends) os
      (schedPick (M.simage p_ends) os hw hos 999 privA h)) d) :
    ((S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = none ∧
      (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 =
        S.lastS os h) ∨
    ∃ e, (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).1 = some e ∧
      S.SStep (M.simage p_ends).code os hw (S.lastS os h) e
        (S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 privA) h d).2 ∧
      ((∃ k rip, e = .exec k rip) ∨ (∃ k n args r ps, e = .call k n args r ps) ∨
        e = .wait 0 ∨ (∃ n, e = .offer 0 n)) := by
  obtain ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩ := hinv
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
      have hdfSched : S.drawSF (M.simage p_ends) os (schedPick (M.simage p_ends) os hw hos 999 privA h) = none :=
        Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hdraw0
      have hpickS : S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 privA) h d =
          (none, S.lastS os h) := by
        unfold S.pickSF
        rw [hdfSched, hpick]
      exact Or.inl ⟨by rw [hpickS], by rw [hpickS]⟩
  | false =>
      by_cases hcode : (M.simage p_ends).code t.rip = some .syscall
      · by_cases hrax0 : t.reg .rax = 0
        · exact sched_pick_syscall0 hf ht hos privA ht0 hstopping hd hbuf hrip16 hio hstops_ne hspawn_none hblocks0
            hrdi hrax8 hrax15 hrandom0 hdone_t hcode hrax0
        · rcases hsys hcode with hrax | hrax | hrax
          · exact absurd hrax hrax0
          · exact sched_pick_syscall1 hf ht hos privA ht0 hstopping hd hbuf hrip16 hio hstops_ne hspawn_none hblocks0
              hdone_t hcode hrax0 hrax
          · exact sched_pick_syscall4 hf ht hos privA ht0 hstopping hd hbuf hrip16 hio hstops_ne hspawn_none hblocks0
              hdone_t hcode hrax0 hrax
      · by_cases hblockedf : t.blocked = false
        · exact sched_pick_exec hf ht hos privA ht0 hstopping hd hbuf hrip16 hio hstops_ne hspawn_none hblocks0
              hdone_t hcode hblockedf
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

end Gabbro.Core.Goal.M1
