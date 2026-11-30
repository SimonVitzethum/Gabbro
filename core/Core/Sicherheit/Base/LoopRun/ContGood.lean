module

public import Core.Sicherheit.Base.LoopRun.ActiveLoopsInvRun
public import Core.Sicherheit.Base.LoopRun.BodyStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! A continuation-indexed verification-condition invariant. `ContGood n` says that the VC
    conditions of the frames of a continuation hold at their current environments. The structural
    VC walk over blocks and statements (`BlockGood`/`StmtGood`/`CoreGood`) is the machine-level
    counterpart of the `wp` calculus; `n` is an unrolling depth, so the walk terminates while each
    recursive call goes to a smaller depth. -/

/-- The postcondition of a machine step, as a dependent function over configuration fields. -/
abbrev ConfigPost := {s : Scope} → Umgebung s → BCont s → Prop

/-- The semantic body condition of a loop: the written induction step holds for every body run
    that returns to the loop head. -/
def BodyGood (functions : List BFunction) (invs : (l : LoopSite) → LoopInv l)
    {scope : Scope} {result : Option (Ty .value)} (condition : Expr scope .bool) (measure : Measure scope)
    (body : BBraced result scope) (env : Umgebung scope) (post : Umgebung scope → Prop) : Prop :=
  invs (.while condition measure body) env →
  exprBool env condition = true →
  ∀ env', BodyRel functions condition measure body env env' → post env'

/-- The global loop-condition premise: every loop head with a true condition satisfies the written
    induction step over its body. This is the structural side of the checked loop bundle; the
    machine-level `LoopVC` carries the same step as a semantic condition over `BodyRel`. -/
def LoopVCsGood (functions : List BFunction) (invs : (l : LoopSite) → LoopInv l) : Prop :=
  ∀ {scope : Scope} {result : Option (Ty .value)} (condition : Expr scope .bool) (measure : Measure scope)
    (body : BBraced result scope) (env : Umgebung scope),
    invs (.while condition measure body) env →
    exprBool env condition = true →
    BodyGood functions invs condition measure body env
      (fun env' => invs (.while condition measure body) env' ∧
        measureValue env' measure < measureValue env measure)

mutual
/-- The structural body condition of a loop frame at depth `n`: the body block is good with the
    postcondition of the continuation below its own fresh loop frame. -/
def LoopBodyGood (n : Nat) (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {scope : Scope} {result : Option (Ty .value)} (condition : Expr scope .bool)
    (measure : Measure scope) (body : BBraced result scope) (env : Umgebung scope)
    (outer : BCont scope) : Prop :=
  match n with
  | 0 => True
  | n + 1 =>
      match body with
      | .braces block =>
          let below := BCont.cons (BFrame.loop condition measure body (measureValue env measure)) outer
          let below' := BCont.cons
            (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) below
          BlockGood n invs functions block env below' (fun {s} e r => ContGood n invs functions r e)
termination_by n


/-- The VC invariant of a continuation at depth `n`. -/
def ContGood (n : Nat) (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {scope : Scope} (rest : BCont scope) (env : Umgebung scope) : Prop :=
  match n with
  | 0 => True
  | n + 1 =>
      match rest with
      | .nil => True
      | .cons frame outer => FrameGood n invs functions frame outer env
termination_by n

/-- The VC invariant of one continuation frame at depth `n`. -/
def FrameGood (n : Nat) (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {outer inner : Scope} (frame : BFrame outer inner) (rest : BCont outer)
    (env : Umgebung inner) : Prop :=
  match n with
  | 0 => True
  | n + 1 =>
      match frame with
      | .block current => BlockGood n invs functions current env rest
          (fun {s} e r => ContGood n invs functions r e)
      | .braced bindings identity =>
          ContGood n invs functions rest (Umgebung.schrumpfe bindings (transportEnv identity env))
      | .loop condition measure body remaining =>
          invs (.while condition measure body) env ∧
          measureValue env measure ≤ remaining ∧
          LoopBodyGood n invs functions condition measure body env rest ∧
          (exprBool env condition = false → ContGood n invs functions rest env) ∧
          (exprBool env condition = true → measureValue env measure = remaining →
            ContGood n invs functions rest env)
      | .forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
          (stop < current → ContGood n invs functions rest env) ∧
          (match body with
           | .braces block =>
               let next := BFrame.forLoop binding rlo rhi start stop
                 (current + 1) typeEq startLower stopUpper (by omega) body
               let bracedFrame : BFrame outer (binding :: outer) := BFrame.braced [binding] (by rfl)
               let below := BCont.cons bracedFrame (BCont.cons next rest)
               let below' := BCont.cons
                 (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) below
               ∀ value : Wert binding.type,
                 BlockGood n invs functions block (Umgebung.erweitere env binding value) below'
                   (fun {s} e r => ContGood n invs functions r e))
      | .foreverLoop body =>
          match body with
          | .braces block =>
              let below := BCont.cons (BFrame.foreverLoop body) rest
              let below' := BCont.cons
                (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) below
              BlockGood n invs functions block env below'
                (fun {s} e r => ContGood n invs functions r e)
      | .breakMark _ _ => True
      | .callReturnVoid callerEnv callerRest => ContGood n invs functions callerRest callerEnv
      | .callReturnBind callerEnv binding block outerRest =>
          ∀ value : Wert binding.type,
            BlockGood n invs functions block (Umgebung.erweitere callerEnv binding value) outerRest
              (fun {s} e r => ContGood n invs functions r e)
termination_by n

/-- The structural VC invariant of a block at depth `n`. -/
def BlockGood (n : Nat) (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (env : Umgebung before) (outerRest : BCont after)
    (post : ConfigPost) : Prop :=
  match n with
  | 0 => True
  | n + 1 =>
      match block with
      | .done => post env outerRest
      | .step stmt rest => StmtGood n invs functions stmt env rest outerRest post
termination_by n

/-- The structural VC invariant of a statement at depth `n`. -/
def StmtGood (n : Nat) (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {result : Option (Ty .value)} {before middle after : Scope}
    (stmt : BStmt result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after) (post : ConfigPost) : Prop :=
  match n with
  | 0 => True
  | n + 1 =>
      match stmt with
      | .empty => BlockGood n invs functions rest env outerRest post
      | .seq first second => StmtGood n invs functions first env (BBlock.step second rest) outerRest post
      | .core form => CoreGood n invs functions form env rest outerRest post
      | .memory _ | .concurrency _ | .external _ | .security _ => True
termination_by n

/-- The structural VC invariant of a core form at depth `n`. -/
def CoreGood (n : Nat) (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {result : Option (Ty .value)} {before middle after : Scope}
    (form : BCore result before middle) (env : Umgebung before)
    (rest : BBlock result middle after) (outerRest : BCont after) (post : ConfigPost) : Prop :=
  match n with
  | 0 => True
  | n + 1 =>
      match form with
      | .letImmutable name _ value =>
          let binding : Binding := ⟨name, exprType value, false, false, false⟩
          BlockGood n invs functions rest (Umgebung.erweitere env binding (value.wert env)) outerRest post
      | .letMutable name _ written _ value fits =>
          let binding := written.binding name true false
          let widened := Wert.widen (exprType value) written.type fits (value.wert env)
          BlockGood n invs functions rest (Umgebung.erweitere env binding widened) outerRest post
      | .letMutableValue name _ value =>
          let binding : Binding := ⟨name, exprType value, true, false, false⟩
          BlockGood n invs functions rest (Umgebung.erweitere env binding (value.wert env)) outerRest post
      | .assign ref _ _ value fits =>
          BlockGood n invs functions rest
            (Umgebung.update ref (Wert.widen (exprType value) _ fits (value.wert env)) env) outerRest post
      | .assignField ref _ _ _ index written value fits =>
          let old := env ref
          let types := recordTypes ref
          let widened := Wert.widen (exprType value) (types.get index) fits (value.wert env)
          BlockGood n invs functions rest (Umgebung.update ref (tupleSet types index widened old) env)
            outerRest post
      | .ite condition yes no =>
          match (if exprBool env condition then yes else no) with
          | .braces block =>
              let bs := BBlock.bindings block
              let identity := BBlock.bindings_append block
              BlockGood n invs functions block env
                (BCont.cons (BFrame.braced bs identity) (restCont rest outerRest)) post
      | .whileMeasure condition measure body =>
          invs (.while condition measure body) env ∧
          (exprBool env condition = false → BlockGood n invs functions rest env outerRest post) ∧
          (exprBool env condition = true →
            match body with
            | .braces block =>
                let next := measureValue env measure
                let below := BCont.cons (BFrame.loop condition measure body next)
                  (restCont rest outerRest)
                let below' := BCont.cons
                  (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) below
                BlockGood n invs functions block env below' post)
      | .variantMatch value arms =>
          match stepCore env functions (BCore.variantMatch value arms) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .optionMatch value binder ordinary someBranch noneBranch =>
          match stepCore env functions
            (BCore.optionMatch value binder ordinary someBranch noneBranch) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .forRange name ordinary lo hi staticLo staticHi body =>
          match stepCore env functions
            (BCore.forRange name ordinary lo hi staticLo staticHi body) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .forever label body =>
          match stepCore env functions (BCore.forever label body) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .callDirect callee =>
          match stepCore env functions (BCore.callDirect callee) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .callIndirect target arguments =>
          match stepCore env functions (BCore.callIndirect target arguments) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .returnValue declared value fits =>
          match stepCore env functions (BCore.returnValue declared value fits) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .returnVoid declared =>
          match stepCore env functions (BCore.returnVoid declared) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .break label =>
          match stepCore env functions (BCore.break label) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .letTuple pattern annotation checked value =>
          match stepCore env functions (BCore.letTuple pattern annotation checked value)
              rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .letOption mutable name ordinary carrier resolved value =>
          match stepCore env functions
            (BCore.letOption mutable name ordinary carrier resolved value) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .bindCall name ordinary written valid call =>
          match stepCore env functions (BCore.bindCall name ordinary written valid call)
              rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .returnOption declared value =>
          match stepCore env functions (BCore.returnOption declared value) rest outerRest with
          | some next => post next.env next.rest
          | none => True
      | .narrowElse source visible publicSource lower upper ordered failure =>
          match stepCore env functions
            (BCore.narrowElse source visible publicSource lower upper ordered failure)
              rest outerRest with
          | some next => post next.env next.rest
          | none => True
termination_by n
end
