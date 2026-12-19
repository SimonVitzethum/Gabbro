module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresBase
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsStep
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsExec

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation cases of the history invariant of `p_ends` (assignment K3-W9) for
  drain, flush, and glitch picks: the drain and flush of a register-only thread are
  impossible, and a glitch needs a faulty cpu.
-/

/-- A drain pick of `p_ends` is impossible (the buffer is empty). -/
theorem endsHistInv_preserved_drain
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
    {icode : S.SInstr} (hicode : (M.simage p_ends).code t.rip = some icode)
    (hreg : ∀ {a i}, (M.simage p_ends).code a = some i → RegInstr i)
    {k : Nat} {tt : S.Thread} {p : S.Pending} {rest : List S.Pending}
    (hk : (S.lastS os h).threads k = some tt) (hbufk : tt.buf = p :: rest)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv0'.1 k hk0] at hk
      cases hk
  subst hk0
  rw [ht0'] at hk
  have htt : t = tt := Option.some.inj hk
  subst htt
  rw [hbuf] at hbufk
  cases hbufk
/-- A flush pick of `p_ends` is impossible (no memory instruction). -/
theorem endsHistInv_preserved_flush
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
    {icode : S.SInstr} (hicode : (M.simage p_ends).code t.rip = some icode)
    (hreg : ∀ {a i}, (M.simage p_ends).code a = some i → RegInstr i)
    {k : Nat} {tt : S.Thread} {o : S.Mem}
    (hk : (S.lastS os h).threads k = some tt) (hdonef : tt.done = false)
    (hblockedf : tt.blocked = false) (hcodef : (M.simage p_ends).code tt.rip = some (.clflush o))
    (henc : o.encodable = true)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv0'.1 k hk0] at hk
      cases hk
  subst hk0
  rw [ht0'] at hk
  have htt : t = tt := Option.some.inj hk
  subst htt
  rw [hicode] at hcodef
  simp only [Option.some.injEq] at hcodef
  exact absurd hcodef ((regInstr_not_mem (hreg hicode)).1 o)
/-- A glitch pick of `p_ends` needs a faulty cpu. -/
theorem endsHistInv_preserved_glitch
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
    {icode : S.SInstr} (hicode : (M.simage p_ends).code t.rip = some icode)
    (hreg : ∀ {a i}, (M.simage p_ends).code a = some i → RegInstr i)
    {k : Nat} {tt : S.Thread} {r : S.GReg} {v : Nat} (hgl : hw.cpuFaults = true)
    (hv : v < 2 ^ 64) (hk : (S.lastS os h).threads k = some tt) (hdonef : tt.done = false)
    (hblockedf : tt.blocked = false)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  rw [hcpu] at hgl
  cases hgl
end Gabbro.Core.Goal.M1
