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
  filled pick that waits without a step, crashes, or faults.
-/

/-- One filled pick with no step preserves the history invariant. -/
theorem endsHistInv_preserved_none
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
    (hgen2 : (S.pickSF (M.simage p_ends) os hw A h d).2 = st')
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
    (h1none : (S.pickSF (M.simage p_ends) os hw A h d).1 = none)
    (h2last : (S.pickSF (M.simage p_ends) os hw A h d).2 = S.lastS os h)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  · have hpick : S.pickSF (M.simage p_ends) os hw A h d = (none, S.lastS os h) :=
      Prod.ext h1none h2last
    have hpicknotbad : (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
        ∀ a v, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [h1none] at hh <;> cases hh
    have hbefore : S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
        h ++ [S.pickSF (M.simage p_ends) os hw A h d] :=
      (beforeHwS_append hnotbad hpicknotbad).trans (congrArg (· ++ _) hfrozen)
    have hlast : S.lastS os (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
        (S.pickSF (M.simage p_ends) os hw A h d).2 := by
      simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
        Option.getD_some] <;> rfl
    have hfa : S.firstAnswerS (M.simage p_ends) 0
        (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
        S.firstAnswerS (M.simage p_ends) 0 h := by
      rw [firstAnswerS_append, h1none]
      simp only [Option.or_none]
    have hsteps_eq : S.stepsOfS (M.simage p_ends) os 0
        (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
        S.stepsOfS (M.simage p_ends) os 0 h := by
      rw [stepsOfS_append]
      simp only [h1none, Option.bind_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ⟨hreach', ?_, ?_, ?_⟩
    · rw [hbefore, hlast, hpick]
      exact hinv0'
    · intro tt htt
      rw [hbefore, hlast, hpick] at htt
      have htt0 : (S.lastS os h).threads 0 = some tt := htt
      rw [ht0'] at htt0
      cases htt0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · skip
        rw [hbefore, hfa]
        exact haiff
      · intro v hv
        skip
        exact hav v (by rw [hbefore, hfa] at hv; exact hv)
      · intro v hv _ _
        skip
        exact harax v (by rw [hbefore, hfa] at hv; exact hv) (by assumption) (by assumption)
      · intro v hv _
        skip
        exact har12 v (by rw [hbefore, hfa] at hv; exact hv) (by assumption)
      · intro hr1 hd1
        have h1 := haloop hr1 hd1
        rw [hbefore, hfa]
        exact h1
      · intro hane
        skip
        have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
          intro hh
          apply hane
          rwa [hbefore, hfa]
        rw [hbefore, hsteps_eq]
        exact hsteps hane_old
    · rw [hbefore]
      have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
        rw [← hfrozen]
        exact hstop
      have hctx0' : (M.simage p_ends).decl.ctxOf t.entry = some 0 := by
        rw [hentry]
        exact hctx0
      have hch : (∀ j k n args r ps,
            (S.pickSF (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
            os.stops n args ≠ some j) ∧
          (∀ k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.trap k)) ∧ ∀ j k, (S.pickSF (M.simage p_ends) os hw A h d).1 ≠ some (.stopNow j k) := by
        refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_, fun j k hh => ?_⟩ <;>
          rw [h1none] at hh <;> cases hh
      exact stopped_append hstop' ⟨t, ht0', hctx0'⟩
        (fun j hj => by rw [hpick]; exact hinv0'.1 j hj) hch
/-- One filled crash pick preserves the history invariant. -/
theorem endsHistInv_preserved_crash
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
    (he : e = .crash)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
  have hbefore : S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
      S.beforeHwS h :=
    beforeHwS_append_bad_singleton hnotbad (Or.inl he1)
  refine ⟨hreach', ?_, ?_, ?_⟩ <;> rw [hbefore]
  · exact hinv0
  · intro tt htt
    exact hcomp tt htt
  · exact hstop
/-- One filled fault pick preserves the history invariant. -/
theorem endsHistInv_preserved_fault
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
    {a v : Nat} (h1 : hw.faults = true) (h2 : v < 256)
    (he : e = .fault a v)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
  have hbefore : S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
      S.beforeHwS h :=
    beforeHwS_append_bad_singleton hnotbad (Or.inr ⟨a, v, he1⟩)
  refine ⟨hreach', ?_, ?_, ?_⟩ <;> rw [hbefore]
  · exact hinv0
  · intro tt htt
    exact hcomp tt htt
  · exact hstop
end Gabbro.Core.Goal.M1
