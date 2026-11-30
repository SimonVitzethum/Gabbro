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
      | empty => exact blockGood_weaken (n := n) rest env outerRest hpost h
      | seq first second =>
          exact stmtGood_weaken (n := n) first env (BBlock.step second rest) outerRest hpost h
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
  cases n with
  | zero =>
      intro h
      rw [CoreGood.eq_def 0 invs functions form env rest outerRest post']
      trivial
  | succ n =>
      intro h
      cases form with
      | letImmutable name _ value =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_weaken (n := n) rest _ outerRest hpost h
      | letMutable name _ written _ value fits =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_weaken (n := n) rest _ outerRest hpost h
      | letMutableValue name _ value =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_weaken (n := n) rest _ outerRest hpost h
      | assign ref _ _ value fits =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_weaken (n := n) rest _ outerRest hpost h
      | assignField ref _ _ _ index written value fits =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_weaken (n := n) rest _ outerRest hpost h
      | ite condition yes no =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          by_cases hcond : exprBool env condition = true
          · simp only [hcond, ↓reduceIte] at h ⊢
            cases yes with
            | braces block =>
                exact blockGood_weaken (n := n) block env _ hpost h
          · simp only [hcond, ↓reduceIte] at h ⊢
            cases no with
            | braces block =>
                exact blockGood_weaken (n := n) block env _ hpost h
      | whileMeasure condition measure body =>
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          rcases h with ⟨hinv, hexit, hbody⟩
          refine ⟨hinv, ?_, ?_⟩
          · intro hfalse
            exact blockGood_weaken (n := n) rest env outerRest hpost (hexit hfalse)
          · intro htrue
            cases body with
            | braces block =>
                exact blockGood_weaken (n := n) block env _ hpost (hbody htrue)
      | variantMatch value arms =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.variantMatch value arms) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.variantMatch value arms) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.variantMatch value arms) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | optionMatch value binder ordinary someBranch noneBranch =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.optionMatch value binder ordinary someBranch noneBranch) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.optionMatch value binder ordinary someBranch noneBranch) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.optionMatch value binder ordinary someBranch noneBranch) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | forRange name ordinary lo hi staticLo staticHi body =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.forRange name ordinary lo hi staticLo staticHi body) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.forRange name ordinary lo hi staticLo staticHi body) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.forRange name ordinary lo hi staticLo staticHi body) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | forever label body =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.forever label body) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.forever label body) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.forever label body) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | callDirect callee =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.callDirect callee) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.callDirect callee) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.callDirect callee) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | callIndirect target arguments =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.callIndirect target arguments) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.callIndirect target arguments) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.callIndirect target arguments) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | returnValue declared value fits =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnValue declared value fits) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnValue declared value fits) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.returnValue declared value fits) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | returnVoid declared =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnVoid declared) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnVoid declared) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.returnVoid declared) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | «break» label =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.break label) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.break label) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.break label) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | letTuple pattern annotation checked value =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.letTuple pattern annotation checked value) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.letTuple pattern annotation checked value) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.letTuple pattern annotation checked value) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | letOption mutable name ordinary carrier resolved value =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.letOption mutable name ordinary carrier resolved value) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.letOption mutable name ordinary carrier resolved value) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.letOption mutable name ordinary carrier resolved value) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | bindCall name ordinary written valid call =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.bindCall name ordinary written valid call) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.bindCall name ordinary written valid call) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.bindCall name ordinary written valid call) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | returnOption declared value =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnOption declared value) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnOption declared value) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.returnOption declared value) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | narrowElse source visible publicSource lower upper ordered failure =>
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.narrowElse source visible publicSource lower upper ordered failure) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.narrowElse source visible publicSource lower upper ordered failure) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.narrowElse source visible publicSource lower upper ordered failure) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
termination_by n

end

end Gabbro.Core.Base.Impl

end
