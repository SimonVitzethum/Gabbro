module

public import Core.Sicherheit.Base.LoopRun.ContGoodMono

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Fixed-depth weakening of the structural verification walk. A condition built with a stronger
    postcondition implies the same walk with a weaker one; unlike depth monotonicity the unrolling
    depth is kept. This is what a machine step needs: the successor's continuation sits two frames
    below the source frame, so the post derived from the source is stronger than the one required
    at the successor's depth. -/

mutual

/-- Weaken the postcondition of a block condition at a fixed depth. -/
theorem blockGood_weaken {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (env : Umgebung before) (outerRest : BCont after)
    {post post' : ConfigPost}
    (hpost : ∀ {s} (e : Umgebung s) (r : BCont s), post e r → post' e r) :
    BlockGood n invs functions block env outerRest post →
    BlockGood n invs functions block env outerRest post' := by
  cases n with
  | zero =>
      intro h
      rw [BlockGood.eq_def 0 invs functions block env outerRest post']
      trivial
  | succ n =>
      intro h
      rw [BlockGood.eq_def (n + 1) invs functions block env outerRest post] at h
      rw [BlockGood.eq_def (n + 1) invs functions block env outerRest post']
      simp only at h ⊢
      cases block with
      | done => exact hpost env outerRest h
      | step stmt restNext =>
          exact stmtGood_weaken (n := n) stmt env restNext outerRest hpost h
termination_by n

/-- Weaken the postcondition of a statement condition at a fixed depth. -/
theorem stmtGood_weaken {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {result : Option (Ty .value)} {before middle after : Scope}
    (stmt : BStmt result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after)
    {post post' : ConfigPost}
    (hpost : ∀ {s} (e : Umgebung s) (r : BCont s), post e r → post' e r) :
    StmtGood n invs functions stmt env rest outerRest post →
    StmtGood n invs functions stmt env rest outerRest post' := by
  cases n with
  | zero =>
      intro h
      rw [StmtGood.eq_def 0 invs functions stmt env rest outerRest post']
      trivial
  | succ n =>
      intro h
      rw [StmtGood.eq_def (n + 1) invs functions stmt env rest outerRest post] at h
      rw [StmtGood.eq_def (n + 1) invs functions stmt env rest outerRest post']
      simp only at h ⊢
      cases stmt with
      | empty => exact hpost env (BCont.cons (BFrame.block rest) outerRest) h
      | seq first second =>
          exact hpost env (BCont.cons
            (BFrame.block (BBlock.step first (BBlock.step second rest))) outerRest) h
      | core form => exact coreGood_weaken (n := n) form env rest outerRest hpost h
      | memory _ | concurrency _ | external _ | security _ => trivial
termination_by n

/-- Weaken the postcondition of a core-form condition at a fixed depth. -/
theorem coreGood_weaken {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {result : Option (Ty .value)} {before middle after : Scope}
    (form : BCore result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after)
    {post post' : ConfigPost}
    (hpost : ∀ {s} (e : Umgebung s) (r : BCont s), post e r → post' e r) :
    CoreGood n invs functions form env rest outerRest post →
    CoreGood n invs functions form env rest outerRest post' := by
  intro h
  cases n with
  | zero =>
      rw [CoreGood.eq_def 0 invs functions form env rest outerRest post']
      trivial
  | succ n =>
      rw [CoreGood.eq_def (n + 1) invs functions form env rest outerRest post] at h
      rw [CoreGood.eq_def (n + 1) invs functions form env rest outerRest post']
      simp only at h ⊢
      cases hstep : stepCore env functions form rest outerRest with
      | none => trivial
      | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
termination_by n

end

end Gabbro.Core.Base.Impl

end
