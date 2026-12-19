module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresBase
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsStep
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsExec
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the history invariant of `p_ends` (assignment K3-W9) along a
  filled call pick that draws no random answer.
-/

/-- One filled undrawn call pick preserves the history invariant. -/
theorem endsHistInv_preserved_call_nodraw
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
    {k r : Nat} {tt : S.Thread} {ps : List S.Pending}
    (hk : (S.lastS os h).threads k = some tt) (hdonex : tt.done = false)
    (hcodei : (M.simage p_ends).code tt.rip = some .syscall)
    (hstops : os.stops (tt.reg .rax) tt.args ≠ some k)
    (hspawn : (os.spawn (tt.reg .rax) tt.args).isSome → tt.buf = [] ∧
      ∀ j, ((S.lastS os h).threads j).isNone →
        (∀ j', j' < j → ((S.lastS os h).threads j').isSome) → r = j ∧ j < 2 ^ 64 - 1)
    (hbuflim : ∀ n, hw.bufLimit = some n → (tt.buf ++ ps).length ≤ n + 1)
    (hblocks : os.blocks (tt.reg .rax) tt.args = true →
      tt.blocked = true ∧ (k, tt.reg .rax) ∈ (S.lastS os h).offer)
    (hrbound : r < 2 ^ 64) (hbytes : ∀ p ∈ ps, ∀ b ∈ p.bytes, b < 256)
    (hans : os.answer (S.lastS os h).hist (tt.reg .rax) tt.args (tt.view (S.lastS os h).mem)
      (S.lastS os h).mapped r ps)
    (hdraw : ¬ S.drawS (M.simage p_ends) (A h) = some [1, 1])
    (hst' : st' = S.callState os hw (S.lastS os h) k tt r ps)
    (he : e = .call k (tt.reg .rax) tt.args r ps)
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
  have hps : ps = [] := os_ps_nil hos _ _ _ _ _ _ _ hans
  subst hps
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
  obtain ⟨t'', ht''0, -, hrip'', hdone'', hblocked'', -, hflags'', hrax'', hregq,
    honly''⟩ :=
    call_props hos hio hinv0'.1 ht0' (hsys hcodei)
      (S.SStep.call ht0' hdonex hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans (by rw [hinv0'.2.2.2]; exact List.not_mem_nil))
  have ht'0 : (S.pickSF (M.simage p_ends) os hw A h d).2.threads 0 = some t'' := by
    rw [hgen2, hst']
    exact ht''0
  have hbefore : S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
      h ++ [S.pickSF (M.simage p_ends) os hw A h d] := by
    have hpicknotbad : (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
        ∀ a v, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
        simp only [Option.some.injEq] at hh <;> cases hh
    rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
  have hinv_next : endsInv (S.lastS os (S.beforeHwS
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]))) := by
    rw [hbefore, hlast, hgen2, hst']
    exact endsInv_step hE hf ht hos0 hhw hinv0'
      (S.SStep.call ht0' hdonex hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans (by rw [hinv0'.2.2.2]; exact List.not_mem_nil))
  · have hrip8or15 : t.rip = 8 ∨ t.rip = 15 := by
      rcases hrip27 with h8 | h8 | h8
      · exfalso
        have hrax0 : t.reg .rax = 0 := hrax2 h8
        have hrdi0 : t.reg .rdi = 0 := hrdi (by omega)
        have hinput0 : (M.simage p_ends).io.input 0 t.args = some 0 := by
          have hgetd : t.args.getD 0 0 = 0 := hrdi0
          rw [hio]
          exact congrArg some hgetd
        by_cases hd2 : S.drawS (M.simage p_ends) (A h) = none
        · have hpickf : S.pickSF (M.simage p_ends) os hw A h d = A h := by
            simp only [S.pickSF, Gabbro.Core.Goal.M1.ProbFresh.drawSF_none_of_drawS_none _ hd2]
          rw [hpickf] at he1
          have hdrawsome : S.drawS (M.simage p_ends) (A h) = some [1, 1] := by
            simp only [S.drawS, he1, hrax0, hinput0, ends_random_decl hf,
              ↓reduceIte]
            rfl
          rw [hdrawsome] at hd2
          cases hd2
        · obtain ⟨ws, hws⟩ : ∃ ws, S.drawS (M.simage p_ends) (A h) = some ws := by
            cases hd2eq : S.drawS (M.simage p_ends) (A h) with
            | none => exact absurd hd2eq hd2
            | some ws => exact ⟨ws, rfl⟩
          have hAhcall : ∃ k n args r0 ps0,
              (A h).1 = some (.call k n args r0 ps0) := by
            obtain ⟨ce, cs, hAh⟩ : ∃ ce cs, A h = (ce, cs) :=
              ⟨(A h).1, (A h).2, Prod.ext rfl rfl⟩
            cases ce with
            | none =>
                exfalso
                have h1' : (A h).1 = none := by rw [hAh]
                have hdrawnone : S.drawS (M.simage p_ends) (A h) = none := by
                  simp only [S.drawS, h1']
                rw [hws] at hdrawnone
                cases hdrawnone
            | some e0 =>
                cases e0 with
                | call k n args r0 ps0 =>
                    exact ⟨k, n, args, r0, ps0, congrArg Prod.fst hAh⟩
                | _ =>
                    exfalso
                    have hdrawnone : S.drawS (M.simage p_ends) (A h) = none := by
                      simp only [S.drawS, hAh]
                    rw [hws] at hdrawnone
                    cases hdrawnone
          obtain ⟨k0, n0, args0, r0, ps0, hAh1⟩ := hAhcall
          have hinput : (M.simage p_ends).io.input n0 args0 = some 0 ∧ n0 = 0 := by
            have hdraw2 : (match (M.simage p_ends).io.input n0 args0 with
                | some q => if (M.simage p_ends).decl.random q = [] then none
                  else some ((M.simage p_ends).decl.random q)
                | none => none) = some ws := by
              have htmp := hws
              simp only [S.drawS, hAh1] at htmp
              exact htmp
            cases hin : (M.simage p_ends).io.input n0 args0 with
            | none =>
                simp only [hin] at hdraw2
                cases hdraw2
            | some q =>
                simp only [hin] at hdraw2
                by_cases hrand : (M.simage p_ends).decl.random q = []
                · simp only [hrand, ↓reduceIte] at hdraw2
                  cases hdraw2
                · simp only [hrand, ↓reduceIte, Option.some.injEq] at hdraw2
                  rw [ends_random_decl hf] at hdraw2
                  by_cases hq : q = 0
                  · subst hq
                    refine ⟨rfl, ?_⟩
                    by_cases hn : n0 = 0
                    · exact hn
                    · exfalso
                      have hnone : S.genericContract.io.input n0 args0 = none := by
                        simp only [S.genericContract, hn, ↓reduceIte]
                      rw [hio, hnone] at hin
                      cases hin
                  · have hrand0 : (M.simage p_ends).decl.random q = [] := by
                      rw [ends_random_decl hf]
                      simp only [hq, ↓reduceIte]
                    simp only [hq, ↓reduceIte] at hdraw2
                    subst hdraw2
                    simp only [S.drawS, hAh1, hin, hrand0, ↓reduceIte] at hws
                    cases hws
          obtain ⟨hinput, hn0⟩ := hinput
          have hws1 : ws = [1, 1] := by
            rw [hn0] at hinput
            have htmp := hws
            simp only [S.drawS, hAh1, hn0, hinput, ends_random_decl hf,
              ↓reduceIte] at htmp
            have htmp2 : some ws = some [1, 1] := htmp.symm
            exact Option.some.inj htmp2
          exact hdraw (by rw [hws, hws1])
      · exact Or.inl h8
      · exact Or.inr h8
    have hrax41 : t.reg .rax = 4 ∨ t.reg .rax = 1 := by
      rcases hrip8or15 with h8 | h8
      · exact Or.inl (hrax8 h8)
      · exact Or.inr (hrax15 h8)
    have hinputnone : (M.simage p_ends).io.input (t.reg .rax) t.args = none := by
      rw [hio]
      rcases hrax41 with hh | hh <;> rw [hh] <;> rfl
    have hfa : S.firstAnswerS (M.simage p_ends) 0
        (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
        S.firstAnswerS (M.simage p_ends) 0 h := by
      rw [hbefore]
      simp only [firstAnswerS_append, he1, hinputnone]
      rw [if_neg (show ¬((none : Option Nat) = some 0) from fun hh => by cases hh)]
      simp only [Option.or_none]
    have hsnew : S.stepsOfS (M.simage p_ends) os 0
        (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
        S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) + 1 := by
      rw [hbefore, stepsOfS_append]
      simp only [hfrozen, he1, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
        beq_self_eq_true, ↓reduceIte]
    refine ⟨hreach', hinv_next, ?_, ?_⟩
    · intro tt htt
      rw [hbefore, hlast] at htt
      rw [ht'0] at htt
      cases htt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro hnone
          rw [hfa] at hnone
          have h2 := haiff.mp hnone
          omega
        · intro hr1
          omega
      · intro v hv
        exact hav v (by rwa [hfa] at hv)
      · intro v _ _ hr2
        exfalso
        omega
      · intro v hv _
        have hvold : S.firstAnswerS (M.simage p_ends) 0 h = some v := by
          rwa [hfa] at hv
        have hv01 := hav v hvold
        rw [hregq .r12 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
          har12 v hvold (by omega)]
        exact Nat.mod_eq_of_lt (lt_two_pow64 v (by omega))
      · intro hr1 hd1
        rcases hrip8or15 with h8 | h15
        · exfalso
          have hdone_true : t''.done = true := by
            rw [hdone'', hrax8 h8]
            simp only [decide_eq_true_eq]
          rw [hdone_true] at hd1
          cases hd1
        · have hdonef : t.done = false := by
            cases hd2 : t.done with
            | false => rfl
            | true => exact absurd (hdonei hd2) (by omega)
          have h1 := haloop (by omega) hdonef
          rw [hfa]
          exact h1
      · intro hane
        have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
          intro hh
          apply hane
          rw [hfa]
          exact hh
        have hb_old := hsteps hane_old
        rw [hblocked'']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfrozen] at hsnew
        by_cases hb : t.blocked = true
        · simp only [hb, ↓reduceIte] at hb_old
          rw [hsnew]
          exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
            (le_of_eq (by rw [hrip'']; rfl))
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hb_old
          rw [hsnew]
          exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
            (by rw [hrip'']; exact Nat.le_succ _)
    · rw [hbefore]
      have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
        rw [← hfrozen]
        exact hstop
      have hch : (∀ j k n args r ps,
            (S.pickSF (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
            os.stops n args ≠ some j) ∧
          (∀ k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.trap k)) ∧ ∀ j k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.stopNow j k) := by
        refine ⟨fun j k n args r ps hh hst => ?_, fun k hh => ?_, fun j k hh => ?_⟩
        · rw [he1] at hh
          simp only [Option.some.injEq, S.SEv.call.injEq] at hh
          obtain ⟨-, hn0c2, -, -, -⟩ := hh
          exact hstops_ne (n := n) (by omega) _ _ hst
        · rw [he1] at hh
          simp only [Option.some.injEq] at hh
          cases hh
        · rw [he1] at hh
          simp only [Option.some.injEq] at hh
          cases hh
      have honly : ∀ j, j ≠ 0 →
          (S.pickSF (M.simage p_ends) os hw A h d).2.threads j = none := by
        intro j hj
        rw [hgen2, hst']
        exact honly'' j hj
      exact stopped_append (ch := S.pickSF (M.simage p_ends) os hw A h d)
        hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
end Gabbro.Core.Goal.M1
