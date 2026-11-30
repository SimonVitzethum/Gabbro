module

public import Core.Sicherheit.Base.LoopRun.Step.Weaken
public import Core.Sicherheit.Base.LoopRun.ContGoodStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Per-step preservation for the advancing statement forms and for core forms. The successor's
    continuation is read from the source invariant at four depths above the target; the source's
    own post is then weakened to the target depth by depth monotonicity. -/

/-- Stepping any core form preserves the invariant. -/
theorem configGood_core_step {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {before middle after : Scope}
    (form : BCore result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.block (BBlock.step (BStmt.core form) rest)) outerRest)
        .running functions))
    {next : BaseConfig} (hstep : stepCore env functions form rest outerRest = some next) :
    ConfigGood invs functions next := by
  intro t
  cases t with
  | zero =>
      change ContGood 0 invs functions next.rest next.env
      rw [ContGood.eq_def 0 invs functions next.rest next.env]
      trivial
  | succ t =>
      cases t with
      | zero =>
          change ContGood 1 invs functions next.rest next.env
          cases hnext : next.rest with
          | nil =>
              rw [ContGood.eq_def 1 invs functions BCont.nil next.env]
              trivial
          | cons frame outer =>
              rw [ContGood.eq_def 1 invs functions (BCont.cons frame outer) next.env]
              simp only
              rw [FrameGood.eq_def 0 invs functions frame outer next.env]
              trivial
      | succ t =>
          have h : ContGood (t + 6) invs functions
              (BCont.cons (BFrame.block (BBlock.step (BStmt.core form) rest)) outerRest) env := by
            simpa only [mk] using hgood (t + 6)
          rw [ContGood.eq_def (t + 6) invs functions _ env] at h
          simp only at h
          rw [FrameGood.eq_def (t + 5) invs functions _ outerRest env] at h
          simp only at h
          rw [BlockGood.eq_def (t + 4) invs functions _ env outerRest] at h
          simp only at h
          rw [StmtGood.eq_def (t + 3) invs functions _ env rest outerRest] at h
          simp only at h
          rw [CoreGood.eq_def (t + 2) invs functions form env rest outerRest
            (fun {s} e r => ContGood (t + 4) invs functions r e)] at h
          simp only at h
          have hv : ContGood (t + 4) invs functions next.rest next.env := by
            simpa only [hstep] using h
          change ContGood (t + 2) invs functions next.rest next.env
          exact contGood_mono (invs := invs) (functions := functions) (n := t + 2) next.rest next.env
            (contGood_mono (invs := invs) (functions := functions) (n := t + 3) next.rest next.env hv)

/-- An empty statement preserves the invariant. -/
theorem configGood_empty {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {before after : Scope}
    (rest : BBlock result before after) (outerRest : BCont after) (env : Umgebung before)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.block (BBlock.step (.empty : BStmt result before before) rest))
        outerRest) .running functions)) :
    ConfigGood invs functions (mk env (BCont.cons (BFrame.block rest) outerRest) .running functions) := by
  intro t
  cases t with
  | zero =>
      change ContGood 0 invs functions (BCont.cons (BFrame.block rest) outerRest) env
      rw [ContGood.eq_def 0 invs functions _ env]
      trivial
  | succ t =>
      cases t with
      | zero =>
          change ContGood 1 invs functions (BCont.cons (BFrame.block rest) outerRest) env
          rw [ContGood.eq_def 1 invs functions _ env]
          simp only
          rw [FrameGood.eq_def 0 invs functions _ outerRest env]
          trivial
      | succ t =>
          have h : ContGood (t + 6) invs functions
              (BCont.cons (BFrame.block (BBlock.step (.empty : BStmt result before before) rest))
                outerRest) env := by
            simpa only [mk] using hgood (t + 6)
          rw [ContGood.eq_def (t + 6) invs functions _ env] at h
          simp only at h
          rw [FrameGood.eq_def (t + 5) invs functions _ outerRest env] at h
          simp only at h
          rw [BlockGood.eq_def (t + 4) invs functions _ env outerRest] at h
          simp only at h
          rw [StmtGood.eq_def (t + 3) invs functions _ env rest outerRest] at h
          simp only at h
          change ContGood (t + 2) invs functions (BCont.cons (BFrame.block rest) outerRest) env
          exact contGood_mono (n := t + 2) _ env
            (contGood_mono (n := t + 3) _ env h)

/-- A sequential statement preserves the invariant. -/
theorem configGood_seq {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {before middle after final : Scope}
    (first : BStmt result before middle) (second : BStmt result middle after)
    (rest : BBlock result after final) (outerRest : BCont final) (env : Umgebung before)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.block (BBlock.step (.seq first second) rest)) outerRest)
        .running functions)) :
    ConfigGood invs functions
      (mk env (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second rest))) outerRest)
        .running functions) := by
  intro t
  cases t with
  | zero =>
      change ContGood 0 invs functions
        (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second rest))) outerRest) env
      rw [ContGood.eq_def 0 invs functions _ env]
      trivial
  | succ t =>
      cases t with
      | zero =>
          change ContGood 1 invs functions
            (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second rest))) outerRest) env
          rw [ContGood.eq_def 1 invs functions _ env]
          simp only
          rw [FrameGood.eq_def 0 invs functions _ outerRest env]
          trivial
      | succ t =>
          have h : ContGood (t + 6) invs functions
              (BCont.cons (BFrame.block (BBlock.step (.seq first second) rest)) outerRest) env := by
            simpa only [mk] using hgood (t + 6)
          rw [ContGood.eq_def (t + 6) invs functions _ env] at h
          simp only at h
          rw [FrameGood.eq_def (t + 5) invs functions _ outerRest env] at h
          simp only at h
          rw [BlockGood.eq_def (t + 4) invs functions _ env outerRest] at h
          simp only at h
          rw [StmtGood.eq_def (t + 3) invs functions _ env rest outerRest] at h
          simp only at h
          change ContGood (t + 2) invs functions
            (BCont.cons (BFrame.block (BBlock.step first (BBlock.step second rest))) outerRest) env
          exact contGood_mono (n := t + 2) _ env
            (contGood_mono (n := t + 3) _ env h)


end Gabbro.Core.Base.Impl

end
