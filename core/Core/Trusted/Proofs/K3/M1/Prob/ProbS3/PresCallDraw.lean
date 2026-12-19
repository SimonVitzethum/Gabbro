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
  filled drawn call pick of a valid adversary.
-/

/-- One filled drawn call pick preserves the history invariant. -/
theorem endsHistInv_preserved_call_draw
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
    (hdraw : S.drawS (M.simage p_ends) (A h) = some [1, 1])
    (hst' : st' = S.callState os hw (S.lastS os h) k tt r ps)
    (he : e = .call k (tt.reg .rax) tt.args r ps)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
  have hosf : os.freshRandom = true := (hos0.freshRandom (by
    show decide (17 ∈ rowsOfText p_ends) = true
    rw [pEnds_text.2.1]
    simp only [decide_eq_true_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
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
  · have hAhreg : ∃ ce cs, A h = (ce, cs) := ⟨(A h).1, (A h).2, Prod.ext rfl rfl⟩
    obtain ⟨ce, cs, hAh⟩ := hAhreg
    have hAhcall : ∃ k n args r0 ps0,
        (A h).1 = some (.call k n args r0 ps0) := by
      cases ce with
      | none =>
          exfalso
          have hdraw2 : S.drawS (M.simage p_ends) (A h) = none := by
            rw [hAh]
            rfl
          rw [hdraw] at hdraw2
          cases hdraw2
      | some e0 =>
          cases e0 with
          | call k n args r0 ps0 => exact ⟨k, n, args, r0, ps0, by rw [hAh]⟩
          | _ =>
              exfalso
              have hdraw2 : S.drawS (M.simage p_ends) (A h) = none := by
                rw [hAh]
                rfl
              rw [hdraw] at hdraw2
              cases hdraw2
    obtain ⟨k0, n0, args0, r0, ps0, hAh1⟩ := hAhcall
    have hinput : (M.simage p_ends).io.input n0 args0 = some 0 ∧ n0 = 0 := by
      have hdraw2 : (match (M.simage p_ends).io.input n0 args0 with
          | some q => if (M.simage p_ends).decl.random q = [] then none
            else some ((M.simage p_ends).decl.random q)
          | none => none) = some [1, 1] := by
        have htmp := hdraw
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
                rw [hio] at hin
                simp only [S.genericContract, hn, ↓reduceIte] at hin
                cases hin
            · simp only [hq, ↓reduceIte] at hdraw2
              cases hdraw2
    obtain ⟨hinput, hn0⟩ := hinput
    have hinj : k0 = 0 ∧ n0 = t.reg .rax ∧ args0 = t.args ∧ d = r ∧ ps0 = [] := by
      have h1 := he1
      simp only [S.pickSF, S.drawSF, hosf, hdraw, S.fillSF, S.fillS, hAh1] at h1
      split at h1
      · simp only [Option.some.injEq, S.SEv.call.injEq] at h1
        obtain ⟨hk0c, hn0c, hargsc, hdc, hpsc⟩ := h1
        exact ⟨hk0c, hn0c, hargsc, hdc, hpsc⟩
      · rename_i hth0
        dsimp only at h1
        simp only [Option.some.injEq, S.SEv.call.injEq] at h1
        obtain ⟨hk0c, -, -, -, -⟩ := h1
        subst hk0c
        rw [ht0'] at hth0
        cases hth0
    obtain ⟨rfl, hn0c, rfl, rfl, rfl⟩ := hinj
    have hpickf : S.pickSF (M.simage p_ends) os hw A h d =
        (some (.call 0 0 t.args d []),
          S.callState os hw (S.lastS os h) 0 t d []) := by
      simp only [S.pickSF, S.drawSF, hosf, hdraw, S.fillSF, S.fillS, hAh1, ht0']
      rw [hn0]
    have hrax0 : t.reg .rax = 0 := by
      rw [← hn0c]
      exact hn0
    have hrip2 : t.rip = 2 := by
      rcases hrip27 with h8 | h8 | h8
      · exact h8
      · exfalso
        have h4 := hrax8 h8
        omega
      · exfalso
        have h1 := hrax15 h8
        omega
    have hrdi0 : t.reg .rdi = 0 := hrdi (by omega)
    have hinput0 : (M.simage p_ends).io.input 0 t.args = some 0 := by
      have hgetd : t.args.getD 0 0 = 0 := hrdi0
      rw [hio]
      exact congrArg some hgetd
    have hafnone : S.firstAnswerS (M.simage p_ends) 0 h = none :=
      haiff.mpr (by omega)
    have hfa : S.firstAnswerS (M.simage p_ends) 0
        (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) = some d := by
      rw [hbefore]
      simp only [firstAnswerS_append, hpickf, hinput0, hafnone, Option.none_or,
        ↓reduceIte]
    have hd01 : d = 0 ∨ d = 1 := by
      have hlt2 : d < 2 := (hd _ hdraw).1
      omega
    have hsnew : S.stepsOfS (M.simage p_ends) os 0
        (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
        S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) + 1 := by
      rw [hbefore, hfrozen, stepsOfS_append]
      simp only [hpickf, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
        beq_self_eq_true, ↓reduceIte]
    have hrip3 : t''.rip = 3 := by
      rw [hrip'', hrip2]
    refine ⟨hreach', hinv_next, ?_, ?_⟩
    · intro tt htt
      rw [hbefore, hlast] at htt
      rw [ht'0] at htt
      cases htt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro hnone
          rw [hfa] at hnone
          cases hnone
        · intro hr1
          omega
      · intro v hv
        rw [hfa] at hv
        simp only [Option.some.injEq] at hv
        subst hv
        exact hd01
      · intro v hv _ _
        rw [hfa] at hv
        simp only [Option.some.injEq] at hv
        subst hv
        rw [hrax'']
        exact Nat.mod_eq_of_lt (lt_two_pow64 d (by
          rcases hd01 with rfl | rfl <;> omega))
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
        have hblocks0' : os.blocks (t.reg .rax) t.args = true := by
          rw [hrax0]
          exact hblocks0
        have hblockedtrue : t.blocked = true := (hblocks hblocks0').1
        rw [hblockedtrue] at hb_old
        simp only [↓reduceIte] at hb_old
        rw [hblocked'']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfrozen] at hsnew
        rw [hsnew]
        exact Nat.le_trans (Nat.add_le_add_right hb_old 1)
          (le_of_eq (by rw [hrip'']; rfl))
    · rw [hbefore]
      have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
        rw [← hfrozen]
        exact hstop
      have hch : (∀ j k n args r ps,
            (S.pickSF (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
            os.stops n args ≠ some j) ∧
          (∀ k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.trap k)) ∧ ∀ j k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.stopNow j k) := by
        refine ⟨fun j k n args r ps hh hst => ?_, fun k hh => ?_, fun j k hh => ?_⟩
        · rw [hpickf] at hh
          simp only [Option.some.injEq, S.SEv.call.injEq] at hh
          obtain ⟨-, hn0c2, -, -, -⟩ := hh
          exact hstops_ne (n := n) (by omega) _ _ hst
        · rw [hpickf] at hh
          simp only [Option.some.injEq] at hh
          cases hh
        · rw [hpickf] at hh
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
