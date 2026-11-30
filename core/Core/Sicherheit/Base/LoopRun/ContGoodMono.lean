module

public import Core.Sicherheit.Base.LoopRun.ContGood

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Depth monotonicity of the structural verification walk. A condition that holds at a deeper
    unrolling also holds at every shallower one. The statements are general in the continuation post
    so that the `ContGood` posts of nested frames line up when a step enters a new body. -/

mutual

/-- A body condition at depth `n + 1` implies the same condition at depth `n`. -/
theorem loopBodyGood_mono {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {scope : Scope} {result : Option (Ty .value)} (condition : Expr scope .bool)
    (measure : Measure scope) (body : BBraced result scope) (env : Umgebung scope)
    (outer : BCont scope) :
    LoopBodyGood (n + 1) invs functions condition measure body env outer →
    LoopBodyGood n invs functions condition measure body env outer := by
  cases n with
  | zero =>
      intro h
      rw [LoopBodyGood.eq_def 0 invs functions condition measure body env outer]
      trivial
  | succ n =>
      intro h
      rw [LoopBodyGood.eq_def (n + 2) invs functions condition measure body env outer] at h
      rw [LoopBodyGood.eq_def (n + 1) invs functions condition measure body env outer]
      simp only at h ⊢
      cases body with
      | braces block =>
          exact blockGood_mono (n := n) block env _
            (fun {s} e r hpost => contGood_mono (n := n) r e hpost) h
termination_by n

/-- A continuation condition at depth `n + 1` implies the same condition at depth `n`. -/
theorem contGood_mono {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {scope : Scope} (rest : BCont scope) (env : Umgebung scope) :
    ContGood (n + 1) invs functions rest env → ContGood n invs functions rest env := by
  cases n with
  | zero =>
      intro h
      rw [ContGood.eq_def 0 invs functions rest env]
      trivial
  | succ n =>
      intro h
      cases rest with
      | nil =>
          rw [ContGood.eq_def (n + 1) invs functions BCont.nil env]
          trivial
      | cons frame outer =>
          rw [ContGood.eq_def (n + 2) invs functions (BCont.cons frame outer) env] at h
          rw [ContGood.eq_def (n + 1) invs functions (BCont.cons frame outer) env]
          simp only at h ⊢
          exact frameGood_mono (n := n) frame outer env h
termination_by n

/-- A frame condition at depth `n + 1` implies the same condition at depth `n`. -/
theorem frameGood_mono {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {outer inner : Scope} (frame : BFrame outer inner) (rest : BCont outer) (env : Umgebung inner) :
    FrameGood (n + 1) invs functions frame rest env → FrameGood n invs functions frame rest env := by
  cases n with
  | zero =>
      intro h
      rw [FrameGood.eq_def 0 invs functions frame rest env]
      trivial
  | succ n =>
      intro h
      rw [FrameGood.eq_def (n + 2) invs functions frame rest env] at h
      rw [FrameGood.eq_def (n + 1) invs functions frame rest env]
      simp only at h ⊢
      cases frame with
      | block current =>
          exact blockGood_mono (n := n) current env rest
            (fun {s} e r hpost => contGood_mono (n := n) r e hpost) h
      | braced bindings identity =>
          exact contGood_mono (n := n) rest (Umgebung.schrumpfe bindings (transportEnv identity env)) h
      | loop condition measure body remaining =>
          rcases h with ⟨hinv, hle, hbody, hexit, hhalt⟩
          exact ⟨hinv, hle, loopBodyGood_mono (n := n) condition measure body env rest hbody,
            fun hfalse => contGood_mono (n := n) rest env (hexit hfalse),
            fun htrue heq => contGood_mono (n := n) rest env (hhalt htrue heq)⟩
      | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
          rcases h with ⟨hdone, hiter⟩
          constructor
          · intro hstop
            exact contGood_mono (n := n) rest env (hdone hstop)
          · cases body with
            | braces block =>
                intro value
                exact blockGood_mono (n := n) block _ _
                  (fun {s} e r hpost => contGood_mono (n := n) r e hpost) (hiter value)
      | foreverLoop body =>
          cases body with
          | braces block =>
              exact blockGood_mono (n := n) block env _
                (fun {s} e r hpost => contGood_mono (n := n) r e hpost) h
      | breakMark label loopEnv =>
          exact h
      | callReturnVoid callerEnv callerRest =>
          exact contGood_mono (n := n) callerRest callerEnv h
      | callReturnBind callerEnv binding block outerRest =>
          intro value
          exact blockGood_mono (n := n) block _ outerRest
            (fun {s} e r hpost => contGood_mono (n := n) r e hpost) (h value)
termination_by n

/-- A block condition at depth `n + 1` implies the corresponding condition at depth `n`. -/
theorem blockGood_mono {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (env : Umgebung before) (outerRest : BCont after)
    {post post' : ConfigPost}
    (hpost : ∀ {s} (e : Umgebung s) (r : BCont s), post e r → post' e r) :
    BlockGood (n + 1) invs functions block env outerRest post →
    BlockGood n invs functions block env outerRest post' := by
  cases n with
  | zero =>
      intro h
      rw [BlockGood.eq_def 0 invs functions block env outerRest post']
      trivial
  | succ n =>
      intro h
      rw [BlockGood.eq_def (n + 2) invs functions block env outerRest post] at h
      rw [BlockGood.eq_def (n + 1) invs functions block env outerRest post']
      simp only at h ⊢
      cases block with
      | done =>
          exact hpost env outerRest h
      | step stmt restNext =>
          exact stmtGood_mono (n := n) stmt env restNext outerRest hpost h
termination_by n

/-- A statement condition at depth `n + 1` implies the corresponding condition at depth `n`. -/
theorem stmtGood_mono {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {result : Option (Ty .value)} {before middle after : Scope}
    (stmt : BStmt result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after)
    {post post' : ConfigPost}
    (hpost : ∀ {s} (e : Umgebung s) (r : BCont s), post e r → post' e r) :
    StmtGood (n + 1) invs functions stmt env rest outerRest post →
    StmtGood n invs functions stmt env rest outerRest post' := by
  cases n with
  | zero =>
      intro h
      rw [StmtGood.eq_def 0 invs functions stmt env rest outerRest post']
      trivial
  | succ n =>
      intro h
      rw [StmtGood.eq_def (n + 2) invs functions stmt env rest outerRest post] at h
      rw [StmtGood.eq_def (n + 1) invs functions stmt env rest outerRest post']
      simp only at h ⊢
      cases stmt with
      | empty =>
          exact blockGood_mono (n := n) rest env outerRest hpost h
      | seq first second =>
          exact stmtGood_mono (n := n) first env (BBlock.step second rest) outerRest hpost h
      | core form =>
          exact coreGood_mono (n := n) form env rest outerRest hpost h
      | memory _ | concurrency _ | external _ | security _ =>
          trivial
termination_by n

/-- A core-form condition at depth `n + 1` implies the corresponding condition at depth `n`. -/
theorem coreGood_mono {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction} {n : Nat}
    {result : Option (Ty .value)} {before middle after : Scope}
    (form : BCore result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after)
    {post post' : ConfigPost}
    (hpost : ∀ {s} (e : Umgebung s) (r : BCont s), post e r → post' e r) :
    CoreGood (n + 1) invs functions form env rest outerRest post →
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
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_mono (n := n) rest
            (Umgebung.erweitere env ⟨name, exprType value, false, false, false⟩ (value.wert env))
            outerRest hpost h
      | letMutable name _ written _ value fits =>
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_mono (n := n) rest
            (Umgebung.erweitere env (written.binding name true false)
              (Wert.widen (exprType value) written.type fits (value.wert env))) outerRest hpost h
      | letMutableValue name _ value =>
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_mono (n := n) rest
            (Umgebung.erweitere env ⟨name, exprType value, true, false, false⟩ (value.wert env))
            outerRest hpost h
      | assign ref _ _ value fits =>
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_mono (n := n) rest
            (Umgebung.update ref (Wert.widen (exprType value) _ fits (value.wert env)) env)
            outerRest hpost h
      | assignField ref _ _ _ index _ value fits =>
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          exact blockGood_mono (n := n) rest _ outerRest hpost h
      | ite condition yes no =>
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          by_cases hcond : exprBool env condition = true
          · simp only [hcond, ↓reduceIte] at h ⊢
            cases yes with
            | braces block =>
                exact blockGood_mono (n := n) block env
                  (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
                    (restCont rest outerRest)) hpost h
          · simp only [hcond, ↓reduceIte] at h ⊢
            cases no with
            | braces block =>
                exact blockGood_mono (n := n) block env
                  (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
                    (restCont rest outerRest)) hpost h
      | whileMeasure condition measure body =>
          rw [CoreGood.eq_def (n + 2) invs functions _ env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions _ env rest outerRest post']
          simp only at h ⊢
          rcases h with ⟨hinv, hexit, hbody⟩
          refine ⟨hinv, ?_, ?_⟩
          · intro hfalse
            exact blockGood_mono (n := n) rest env outerRest hpost (hexit hfalse)
          · intro htrue
            cases body with
            | braces block =>
                exact blockGood_mono (n := n) block env
                  (BCont.cons
                    (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
                    (BCont.cons (BFrame.loop condition measure (BBraced.braces block)
                      (measureValue env measure))
                      (restCont rest outerRest))) hpost (hbody htrue)
      | variantMatch value arms =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.variantMatch value arms) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.variantMatch value arms) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.variantMatch value arms) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | optionMatch value binder ordinary someBranch noneBranch =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.optionMatch value binder ordinary someBranch noneBranch) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.optionMatch value binder ordinary someBranch noneBranch) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.optionMatch value binder ordinary someBranch noneBranch) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | forRange name ordinary lo hi staticLo staticHi body =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.forRange name ordinary lo hi staticLo staticHi body) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.forRange name ordinary lo hi staticLo staticHi body) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.forRange name ordinary lo hi staticLo staticHi body) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | forever label body =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.forever label body) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.forever label body) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.forever label body) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | callDirect callee =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.callDirect callee) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.callDirect callee) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.callDirect callee) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | callIndirect target arguments =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.callIndirect target arguments) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.callIndirect target arguments) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.callIndirect target arguments) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | returnValue declared value fits =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.returnValue declared value fits) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnValue declared value fits) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.returnValue declared value fits) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | returnVoid declared =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.returnVoid declared) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnVoid declared) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.returnVoid declared) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | «break» label =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.break label) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.break label) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.break label) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | letTuple pattern annotation checked value =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.letTuple pattern annotation checked value) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.letTuple pattern annotation checked value) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.letTuple pattern annotation checked value) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | letOption mutable name ordinary carrier resolved value =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.letOption mutable name ordinary carrier resolved value) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.letOption mutable name ordinary carrier resolved value) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.letOption mutable name ordinary carrier resolved value) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | bindCall name ordinary written valid call =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.bindCall name ordinary written valid call) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.bindCall name ordinary written valid call) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.bindCall name ordinary written valid call) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | returnOption declared value =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.returnOption declared value) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.returnOption declared value) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.returnOption declared value) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
      | narrowElse source visible publicSource lower upper ordered failure =>
          rw [CoreGood.eq_def (n + 2) invs functions (BCore.narrowElse source visible publicSource lower upper ordered failure) env rest outerRest post] at h
          rw [CoreGood.eq_def (n + 1) invs functions (BCore.narrowElse source visible publicSource lower upper ordered failure) env rest outerRest post']
          simp only at h ⊢
          cases hstep : stepCore env functions (BCore.narrowElse source visible publicSource lower upper ordered failure) rest outerRest with
          | none => trivial
          | some next => exact hpost next.env next.rest (by simpa only [hstep] using h)
termination_by n
end

end Gabbro.Core.Base.Impl

end
