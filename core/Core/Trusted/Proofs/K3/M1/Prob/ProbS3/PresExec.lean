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
  filled pick that executes one template instruction.
-/

/-- One filled pick executing one instruction of `p_ends` preserves the history invariant. -/
theorem endsHistInv_preserved_exec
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
    (hreach' : S.ReachedS (M.simage p_ends) os hw A (h ++ [S.pickS (M.simage p_ends) os hw A h d]))
    (hlast : S.lastS os (h ++ [S.pickS (M.simage p_ends) os hw A h d]) = (S.pickS (M.simage p_ends) os hw A h d).2)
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
    (hgen2 : (S.pickS (M.simage p_ends) os hw A h d).2 = st') (he1 : (S.pickS (M.simage p_ends) os hw A h d).1 = some e)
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
    {k : Nat} {tt t'' : S.Thread} {i : S.SInstr} {m' : S.Bytes}
    (hk : (S.lastS os h).threads k = some tt) (hdonex : tt.done = false)
    (hblockedx : tt.blocked = false) (hcodei : (M.simage p_ends).code tt.rip = some i)
    (henc : i.encodable = true)
    (hexec : S.Exec hw (S.lastS os h).starts (S.lastS os h).mem tt i t'' m')
    (hbl : ∀ n, hw.bufLimit = some n → t''.buf.length ≤ n + 1)
    (hmf : i = .mfence → ∀ a, (k, a) ∉ (S.lastS os h).flushing)
    (hsp : ∀ o r, (i = .xchg o r ∨ i = .cmpxchg o r) →
      hw.splitDetect = false ∨ tt.addr o % 64 ≤ 56)
    (hst' : st' = ⟨fun j => if j = k then some t'' else (S.lastS os h).threads j, m',
      (S.lastS os h).durable,
      (match i with
      | .xchg o _ | .cmpxchg o _ => (S.wordsOf (tt.addr o) 8).map
          (fun w => (some k, w, S.read64 (S.lastS os h).mem w, [])) ++ (S.lastS os h).stale
      | .lfence => (S.lastS os h).stale.map (fun e => (e.1, e.2.1, e.2.2.1, k :: e.2.2.2))
      | _ => (S.lastS os h).stale),
      (S.lastS os h).starts,
      (match i with
      | .div r => ((tt.reg .rdx * S.wordMod + tt.reg .rax) / tt.reg r,
          (tt.reg .rdx * S.wordMod + tt.reg .rax) % tt.reg r)
      | _ => (S.lastS os h).quot),
      (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer⟩)
    (he : e = .exec k tt.rip)
    : endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickS (M.simage p_ends) os hw A h d]) := by
  subst he
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv0'.1 k hk0] at hk
      cases hk
  subst hk0
  rw [ht0'] at hk
  have htt : tt = t := by
    injection hk with hk'
    exact hk'.symm
  subst htt
  have hpicknotbad : (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some .crash ∧
      ∀ a v, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.fault a v) := by
    refine ⟨fun hh => ?_, fun a v hh => ?_⟩ <;> rw [he1] at hh <;>
      simp only [Option.some.injEq] at hh <;> cases hh
  have hbefore : S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d]) =
      h ++ [S.pickS (M.simage p_ends) os hw A h d] := by
    rw [beforeHwS_append hnotbad hpicknotbad, hfrozen]
  have hinv_next : endsInv (S.lastS os (S.beforeHwS
      (h ++ [S.pickS (M.simage p_ends) os hw A h d]))) := by
    rw [hbefore, hlast, hgen2, hst']
    exact endsInv_step hE hf ht hos0 hhw hinv0'
      (S.SStep.exec ht0' hdonex hblockedx hcodei henc hexec hbl hmf hsp)
  have hfa : S.firstAnswerS (M.simage p_ends) 0
      (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
      S.firstAnswerS (M.simage p_ends) 0 h := by
    rw [hbefore]
    simp only [firstAnswerS_append, he1, Option.or_none]
  have hsnew : S.stepsOfS (M.simage p_ends) os 0
      (S.beforeHwS (h ++ [S.pickS (M.simage p_ends) os hw A h d])) =
      S.stepsOfS (M.simage p_ends) os 0 h + 1 := by
    rw [hbefore, stepsOfS_append]
    simp only [he1, S.SEv.thread, ht0', hentry, hctx0, Option.bind_some,
      beq_self_eq_true, ↓reduceIte]
  refine ⟨hreach', hinv_next, ?_, ?_⟩
  · intro tt htt
    rw [hbefore, hlast] at htt
    have ht''0 : (S.pickS (M.simage p_ends) os hw A h d).2.threads 0 =
        some t'' := by
      rw [hgen2, hst']
      rfl
    rw [ht''0] at htt
    cases htt
    exact endsHistInv_exec hf ht hcodei hexec (hinv0'.2.2 tt ht0')
      ⟨haiff, hav, harax, har12, haloop, hsteps⟩ hfa hsnew hdonex hblockedx
  · rw [hbefore]
    have hstop' : ¬ S.StoppedS (M.simage p_ends) os 0 h := by
      rw [← hfrozen]
      exact hstop
    have hch : (∀ j k n args r ps,
          (S.pickS (M.simage p_ends) os hw A h d).1 = some (.call k n args r ps) →
          os.stops n args ≠ some j) ∧
        ∀ k, (S.pickS (M.simage p_ends) os hw A h d).1 ≠ some (.trap k) := by
      refine ⟨fun j k n args r ps hh _ => ?_, fun k hh => ?_⟩ <;>
        rw [he1] at hh <;> simp only [Option.some.injEq] at hh <;> cases hh
    have honly : ∀ j, j ≠ 0 →
        (S.pickS (M.simage p_ends) os hw A h d).2.threads j = none := by
      intro j hj
      rw [hgen2, hst']
      simp only [hj, ↓reduceIte]
      exact hinv0'.1 j hj
    exact stopped_append (ch := S.pickS (M.simage p_ends) os hw A h d)
      hstop' ⟨tt, ht0', hctx_of_t⟩ honly hch
end Gabbro.Core.Goal.M1
