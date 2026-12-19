module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresBase
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsStep
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsExec

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the history invariant of `p_ends` (assignment K3-W9) along a
  filled wait pick of a valid adversary.
-/

/-- One filled wait pick preserves the history invariant. -/
theorem endsHistInv_preserved_wait
    {M : CodeModel} {os : S.Os} {hw : S.SHw} {A : S.SAdversary}
    {h : List S.SChoice} {d : Nat} {t : S.Thread} {st' : S.SState} {e : S.SEv}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw)
    (hinv0' : endsInv (S.lastS os h)) (ht0' : (S.lastS os h).threads 0 = some t)
    (hentry : t.entry = 0) (hbuf : t.buf = [])
    (hrip16 : t.rip ≤ 16) (hdonei : t.done = true → t.rip = 9)
    (hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0)
    (hctx_of_t : (M.simage p_ends).decl.ctxOf t.entry = some 0)
    (hreach' : S.ReachedSF (M.simage p_ends) os hw A (h ++ [S.pickSF (M.simage p_ends) os hw A h d]))
    (hlast : S.lastS os (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) = (S.pickSF (M.simage p_ends) os hw A h d).2)
    (hnotbad : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v))
    (hfrozen : S.beforeHwS h = h)
    (hstop : ¬ S.StoppedS (M.simage p_ends) os 0 (S.beforeHwS h))
    (hinv0 : endsInv (S.lastS os (S.beforeHwS h)))
    (hcomp : ∀ tt, (S.lastS os (S.beforeHwS h)).threads 0 = some tt →
      (S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = none ↔ tt.rip ≤ 2) ∧
      (∀ v, S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v → v = 0 ∨ v = 1) ∧
      (∀ v, S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v →
        3 ≤ tt.rip → tt.rip ≤ 7 → tt.reg .rax = v) ∧
      (∀ v, S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some v →
        4 ≤ tt.rip → tt.reg .r12 = v) ∧
      (9 ≤ tt.rip → tt.done = false →
        S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) = some 1) ∧
      (S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) ≠ some 1 →
        S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) ≤
        2 * tt.rip + 4 + (if tt.blocked then 2 else 1)))
    (haiff : S.firstAnswerS (M.simage p_ends) 0 h = none ↔ t.rip ≤ 2)
    (hav : ∀ v, S.firstAnswerS (M.simage p_ends) 0 h = some v → v = 0 ∨ v = 1)
    (harax : ∀ v, S.firstAnswerS (M.simage p_ends) 0 h = some v →
      3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax = v)
    (har12 : ∀ v, S.firstAnswerS (M.simage p_ends) 0 h = some v →
      4 ≤ t.rip → t.reg .r12 = v)
    (haloop : 9 ≤ t.rip → t.done = false →
      S.firstAnswerS (M.simage p_ends) 0 h = some 1)
    (hsteps : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 →
      S.stepsOfS (M.simage p_ends) os 0 h ≤ 2 * t.rip + 4 + (if t.blocked then 2 else 1))
    (hgen2 : (S.pickSF (M.simage p_ends) os hw A h d).2 = st') (he1 : (S.pickSF (M.simage p_ends) os hw A h d).1 = some e)
    (hio : (M.simage p_ends).io = S.genericContract.io) (hcpu : hw.cpuFaults = false)
    (hsys : (M.simage p_ends).code t.rip = some .syscall →
      t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4)
    (hstops_ne : ∀ {n : Nat}, n ≠ 8 → ∀ args j, os.stops n args ≠ some j)
    (hspawn_none : ∀ {n : Nat}, n ≠ 3 → ∀ args, os.spawn n args = none)
    (hblocks0 : os.blocks 0 t.args = true)
    (hd : Ref.Drawable (S.drawS (M.simage p_ends) (A h)) d)
    (hrdi : 1 ≤ t.rip → t.reg .rdi = 0) (hrax2 : t.rip = 2 → t.reg .rax = 0)
    (hrax8 : t.rip = 8 → t.reg .rax = 4) (hrax15 : t.rip = 15 → t.reg .rax = 1)
    (hicode : ∃ i, (M.simage p_ends).code t.rip = some i)
    (hreg : ∀ {a i}, (M.simage p_ends).code a = some i → RegInstr i)
    {k : Nat} {tt : S.Thread}
    (hk : (S.lastS os h).threads k = some tt) (hdonex : tt.done = false)
    (hcodei : (M.simage p_ends).code tt.rip = some .syscall)
    (hblocks : os.blocks (tt.reg .rax) tt.args = true) (hblockedf : tt.blocked = false)
    (hst' : st' = ⟨fun j => if j = k then some { tt with blocked := true }
      else (S.lastS os h).threads j, (S.lastS os h).mem, (S.lastS os h).durable,
      (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
      (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer, (S.lastS os h).hist, (S.lastS os h).stopping⟩)
    (he : e = .wait k)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv0'.1 k hk0] at hk
      cases hk
  subst hk0
  rw [ht0'] at hk
  have htt : t = tt := Option.some.inj hk
  subst htt
  have hrax0 : t.reg .rax = 0 := by
    have hba := hos.blocksAgree (t.reg .rax) t.args
    rw [hblocks] at hba
    exact beq_iff_eq.mp hba.symm
  have hrip27 : t.rip = 2 ∨ t.rip = 8 ∨ t.rip = 15 := by
    have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨
        t.rip = 5 ∨ t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨
        t.rip = 11 ∨ t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨
        t.rip = 16 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [ends_code_table hf ht, h] at hcodei <;>
      simp only [↓reduceIte, Option.some.injEq] at hcodei
    all_goals first
      | exact Or.inl h
      | exact Or.inr (Or.inl h)
      | exact Or.inr (Or.inr h)
      | cases hcodei
  have hrip2 : t.rip = 2 := by
    rcases hrip27 with h8 | h8 | h8
    · exact h8
    · exfalso
      have h4 := hrax8 h8
      omega
    · exfalso
      have h1 := hrax15 h8
      omega
  have hpicknotbad : (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
      ∀ a v, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
    refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
      simp only [Option.some.injEq] at hh <;> cases hh
  have hbefore : S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
      h ++ [S.pickSF (M.simage p_ends) os hw A h d] := by
    rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
  have hinv_next : endsInv (S.lastS os (S.beforeHwS
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]))) := by
    rw [hbefore, hlast, hgen2, hst']
    exact endsInv_step hE hf ht hos0 hhw hinv0'
      (S.SStep.wait ht0' hdonex hcodei hblocks hblockedf
        (by rw [hinv0'.2.2.2]; exact List.not_mem_nil))
  have hfa : S.firstAnswerS (M.simage p_ends) 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen]
    simp only [firstAnswerS_append, he1, Option.or_none]
  have hsnew : S.stepsOfS (M.simage p_ends) os 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) + 1 := by
    rw [hbefore, hfrozen, stepsOfS_append]
    simp only [he1, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
      beq_self_eq_true, ↓reduceIte]
  have hafnone : S.firstAnswerS (M.simage p_ends) 0 h = none :=
    haiff.mpr (by omega)
  have ht'0 : (S.pickSF (M.simage p_ends) os hw A h d).2.threads 0 =
      some { t with blocked := true } := by
    rw [hgen2, hst']
    rfl
  have hrip' : ({ t with blocked := true } : S.Thread).rip = t.rip := rfl
  refine ⟨hreach', hinv_next, ?_, ?_⟩
  · intro tt htt
    rw [hbefore, hlast] at htt
    rw [ht'0] at htt
    cases htt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hnone
        rw [hfa, hfrozen] at hnone
        have h2 := haiff.mp hnone
        omega
      · intro _
        rw [hfa, hfrozen]
        exact haiff.mpr (by omega)
    · intro v hv
      rw [hfa, hfrozen] at hv
      rw [hafnone] at hv
      cases hv
    · intro v _ hr1 _
      exfalso
      omega
    · intro v _ hr1
      exfalso
      omega
    · intro hr1 _
      exfalso
      omega
    · intro hane
      have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
        rw [hafnone]
        intro hh
        cases hh
      have hb_old := hsteps hane_old
      rw [hblockedf] at hb_old
      simp only [Bool.false_eq_true, ↓reduceIte] at hb_old
      have hb' : ({ t with blocked := true } : S.Thread).blocked = true := rfl
      rw [hb']
      simp only [↓reduceIte]
      rw [hfrozen] at hsnew
      rw [hsnew]
      exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
        (le_of_eq rfl)
  · rw [hbefore]
    have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
      rw [← hfrozen]
      exact hstop
    have hch : (∀ j k n args r ps,
          (S.pickSF (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
          os.stops n args ≠ some j) ∧
        (∀ k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.trap k)) ∧ ∀ j k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.stopNow j k) := by
      refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_, fun j k hh => ?_⟩ <;>
        rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
    have honly : ∀ j, j ≠ 0 →
        (S.pickSF (M.simage p_ends) os hw A h d).2.threads j = none := by
      intro j hj
      rw [hgen2, hst']
      simp only [hj, ↓reduceIte]
      exact hinv0'.1 j hj
    exact stopped_append (ch := S.pickSF (M.simage p_ends) os hw A h d)
      hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
end Gabbro.Core.Goal.M1
