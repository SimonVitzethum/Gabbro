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
  filled pick of a sampled, eviction, or flushing pick of a valid adversary.
-/

/-- One filled sampled pick preserves the history invariant. -/
theorem endsHistInv_preserved_sampled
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
    {src : S.Src} {v : Nat}
    (h1 : hw.sampling = true ∨ (hw.specFollowsCode = false ∧
      ((∃ a, src = .mem a) ∨ (∃ j r, src = .reg j r) ∨ ∃ j, src = .flags j)))
    (h2 : (∀ j r, src = .reg j r → ∃ tt, (S.lastS os h).threads j = some tt ∧
        tt.done = false) ∧
      ∀ j, src = .flags j → ∃ tt, (S.lastS os h).threads j = some tt ∧ tt.done = false)
    (h3 : v < 2 ^ 64) (h4 : (S.lastS os h).sampleOf hw 0 none src = some v)
    (hst' : st' = (S.lastS os h))
    (he : e = .sampled src v)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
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
      (S.SStep.sampled h1 h2 h3 h4)
  have hfa : S.firstAnswerS (M.simage p_ends) 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen]
    simp only [firstAnswerS_append, he1, Option.or_none]
  have hsnew : S.stepsOfS (M.simage p_ends) os 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen, stepsOfS_append]
    simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have ht'0 : (S.pickSF (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
    rw [hgen2, hst']
    exact ht0'
  refine ⟨hreach', hinv_next, ?_, ?_⟩
  · intro tt htt
    rw [hbefore, hlast] at htt
    rw [ht'0] at htt
    cases htt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfa, hfrozen]
      exact haiff
    · intro v hv
      exact hav v (by rwa [hfa, hfrozen] at hv)
    · intro v hv _ _
      exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
    · intro v hv _
      exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
    · intro hr1 hd1
      rw [hfa, hfrozen]
      exact haloop hr1 hd1
    · intro hane
      have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
        intro hh
        apply hane
        rw [hfa, hfrozen]
        exact hh
      rw [hsnew, hfrozen]
      exact hsteps hane_old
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
      exact hinv0'.1 j hj
    exact stopped_append (ch := S.pickSF (M.simage p_ends) os hw A h d)
      hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
/-- One filled eviction pick preserves the history invariant. -/
theorem endsHistInv_preserved_evict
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
    {w : Nat}
    (hst' : st' = ⟨(S.lastS os h).threads, (S.lastS os h).mem,
      fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true then
        (S.lastS os h).mem x else (S.lastS os h).durable x,
      (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
      (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer, (S.lastS os h).hist, (S.lastS os h).stopping⟩)
    (he : e = .evict w)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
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
    exact endsInv_step hE hf ht hos0 hhw hinv0' S.SStep.evict
  have hfa : S.firstAnswerS (M.simage p_ends) 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen]
    simp only [firstAnswerS_append, he1, Option.or_none]
  have hsnew : S.stepsOfS (M.simage p_ends) os 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen, stepsOfS_append]
    simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have ht'0 : (S.pickSF (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
    rw [hgen2, hst']
    exact ht0'
  refine ⟨hreach', hinv_next, ?_, ?_⟩
  · intro tt htt
    rw [hbefore, hlast] at htt
    rw [ht'0] at htt
    cases htt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfa, hfrozen]
      exact haiff
    · intro v hv
      exact hav v (by rwa [hfa, hfrozen] at hv)
    · intro v hv _ _
      exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
    · intro v hv _
      exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
    · intro hr1 hd1
      rw [hfa, hfrozen]
      exact haloop hr1 hd1
    · intro hane
      have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
        intro hh
        apply hane
        rw [hfa, hfrozen]
        exact hh
      rw [hsnew, hfrozen]
      exact hsteps hane_old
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
      exact hinv0'.1 j hj
    exact stopped_append (ch := S.pickSF (M.simage p_ends) os hw A h d)
      hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
/-- One filled flushing-completion pick preserves the history invariant. -/
theorem endsHistInv_preserved_flushDone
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
    {k a : Nat} (hmem : (k, a) ∈ (S.lastS os h).flushing)
    (hst' : st' = ⟨(S.lastS os h).threads, (S.lastS os h).mem,
      fun x => if a ≤ x ∧ x < a + 8 ∧ os.persistent x = true then (S.lastS os h).mem x
        else (S.lastS os h).durable x,
      (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
      (S.lastS os h).flushing.erase (k, a), (S.lastS os h).mapped, (S.lastS os h).offer, (S.lastS os h).hist, (S.lastS os h).stopping⟩)
    (he : e = .flushDone k a)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  subst he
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
      (S.SStep.flushDone hmem)
  have hfa : S.firstAnswerS (M.simage p_ends) 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.firstAnswerS (M.simage p_ends) 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen]
    simp only [firstAnswerS_append, he1, Option.or_none]
  have hsnew : S.stepsOfS (M.simage p_ends) os 0
      (S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d])) =
      S.stepsOfS (M.simage p_ends) os 0 (S.beforeHwS h) := by
    rw [hbefore, hfrozen, stepsOfS_append]
    simp only [he1, S.SEv.thread, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have ht'0 : (S.pickSF (M.simage p_ends) os hw A h d).2.threads 0 = some t := by
    rw [hgen2, hst']
    exact ht0'
  refine ⟨hreach', hinv_next, ?_, ?_⟩
  · intro tt htt
    rw [hbefore, hlast] at htt
    rw [ht'0] at htt
    cases htt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfa, hfrozen]
      exact haiff
    · intro v hv
      exact hav v (by rwa [hfa, hfrozen] at hv)
    · intro v hv _ _
      exact harax v (by rwa [hfa, hfrozen] at hv) (by assumption) (by assumption)
    · intro v hv _
      exact har12 v (by rwa [hfa, hfrozen] at hv) (by assumption)
    · intro hr1 hd1
      rw [hfa, hfrozen]
      exact haloop hr1 hd1
    · intro hane
      have hane_old : S.firstAnswerS (M.simage p_ends) 0 h ≠ some 1 := by
        intro hh
        apply hane
        rw [hfa, hfrozen]
        exact hh
      rw [hsnew, hfrozen]
      exact hsteps hane_old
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
      exact hinv0'.1 j hj
    exact stopped_append (ch := S.pickSF (M.simage p_ends) os hw A h d)
      hstop' ⟨t, ht0', hctx_of_t⟩ honly hch
end Gabbro.Core.Goal.M1
