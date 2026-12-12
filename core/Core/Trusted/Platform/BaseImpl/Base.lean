module

public import Core.Trusted.Code

/-
  The base calculus, syntax and pure evaluation (PERFECT-MODEL §3.1, step M4): a structured
  kernel language over the word and handle register files of machine A (`Ctl.reg`,
  `Ctl.cap`, with message registers read through `msgPayload`/`msgPresent`; the `lab`, `rel`
  and `taken` files are machine bookkeeping, not base values), intrinsically typed by
  register file. This tranche covers, of what the instruction machine executes: assignment,
  branching, bounded loops, allocation and release, atomic accesses, locks, spawn and join,
  questions and answers, and stopping. Not yet in this tranche (later tranches, each with
  its `Impl` rule): swap, fence, switchDomain, clock, crypto, wrap, ctEq, mark, require,
  assert, grant, pick, quarantine, revoke, erase, persist, protect, share, hash, mac,
  flushTiming, preempt, allocS; `jump` is not a later tranche but structured away into
  `branch`/`loop`, never a base constructor. It is syntax and evaluation only — no machine: the `Impl`
  rules over this syntax are stated per machine (A here, B as the axiomatic reading, and S
  as the image machine, whose refinement is the security-critical one), and `Den` over the
  same syntax comes with them. A loop carries its fuel as a constant bound in this skeleton
  (the measure expression enters with the next tranche); `alloc` carries its layout as the
  instruction does. There is no handle-assignment construct: the instruction machine has no
  silent cap-register copy (`pick` is total via a default, but yields `noCap` or a different
  held entry once the handle was granted away, revoked, quarantined, freed, ended with its
  context, or protected under a different write flag), so handle renaming is a compiler
  register-allocation matter, not a base construct.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A register file of the base calculus, matching the three register files of `Ctl`. -/
inductive BaseTy where
  | word
  | handle
  | msg
  deriving DecidableEq

/-- The values of a register file: words, handles, optional messages. -/
def BaseTy.Value : BaseTy → Type
  | .word => Nat
  | .handle => Cap
  | .msg => Option Msg

/-- A pure expression of the base calculus, typed by the register file it reads into. -/
inductive BaseExpr : BaseTy → Type where
  | const (n : Nat) : BaseExpr .word
  | var (r : Reg) : BaseExpr .word
  | binop (o : ArithOp) (a b : BaseExpr .word) : BaseExpr .word
  | msgPayload (r : Reg) : BaseExpr .word
  | msgPresent (r : Reg) : BaseExpr .word

/-- Evaluation of a pure expression in a control state: reads only, no step, no effect. -/
def BaseExpr.eval {ty : BaseTy} (l : Ctl) : BaseExpr ty → BaseTy.Value ty
  | .const n => n
  | .var r => l.reg r
  | .binop o a b => ArithOp.eval o (BaseExpr.eval l a) (BaseExpr.eval l b)
  | .msgPayload r => (l.msg r).map Msg.payload |>.getD 0
  | .msgPresent r => if (l.msg r).isSome then (1 : Nat) else (0 : Nat)

theorem BaseExpr.eval_const {l : Ctl} {n : Nat} :
    BaseExpr.eval l (.const n) = n :=
  rfl

theorem BaseExpr.eval_var {l : Ctl} {r : Reg} :
    BaseExpr.eval l (.var r) = l.reg r :=
  rfl

theorem BaseExpr.eval_binop {l : Ctl} {o : ArithOp} {a b : BaseExpr .word} :
    BaseExpr.eval l (.binop o a b) =
      ArithOp.eval o (BaseExpr.eval l a) (BaseExpr.eval l b) :=
  rfl

theorem BaseExpr.eval_msgPayload {l : Ctl} {r : Reg} :
    BaseExpr.eval l (.msgPayload r) = (l.msg r).elim 0 Msg.payload := by
  show Option.getD ((l.msg r).map Msg.payload) 0 = (l.msg r).elim 0 Msg.payload
  cases l.msg r <;> rfl

theorem BaseExpr.eval_msgPresent {l : Ctl} {r : Reg} :
    BaseExpr.eval l (.msgPresent r) = (if (l.msg r).isSome then (1 : Nat) else (0 : Nat)) :=
  rfl

/-- The label a word expression's value carries in a control state, as `Exec` sets it on
    assignment: constants and presence tests are unlabelled, variables carry their register's
    label, operations join, a message payload carries the message's label. -/
def BaseExpr.labelEval (l : Ctl) : BaseExpr .word → Nat
  | .const _ => 0
  | .var r => l.lab r
  | .binop _ a b => joinLabel (BaseExpr.labelEval l a) (BaseExpr.labelEval l b)
  | .msgPayload r => (l.msg r).elim 0 Msg.label
  | .msgPresent _ => 0

theorem BaseExpr.labelEval_const {l : Ctl} {n : Nat} :
    BaseExpr.labelEval l (.const n) = 0 := by
  simp only [BaseExpr.labelEval]

theorem BaseExpr.labelEval_var {l : Ctl} {r : Reg} :
    BaseExpr.labelEval l (.var r) = l.lab r := by
  simp only [BaseExpr.labelEval]

theorem BaseExpr.labelEval_binop {l : Ctl} {o : ArithOp} {a b : BaseExpr .word} :
    BaseExpr.labelEval l (.binop o a b) =
      joinLabel (BaseExpr.labelEval l a) (BaseExpr.labelEval l b) := by
  simp only [BaseExpr.labelEval]

/-- A statement of the base calculus (first tranche): structured control over the constructs
    the instruction machine executes. -/
inductive Base where
  | skip
  | seq (a b : Base)
  | assign (r : Reg) (e : BaseExpr .word)
  | branch (c : BaseExpr .word) (t e : Base)
  | loop (fuel : Nat) (body : Base)
  | alloc (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat))
      (exec : Bool)
  | free (k : Reg)
  | load (r k off : Reg) (order : Order) (ty width : Nat)
  | store (k off v : Reg) (order : Order) (ty width : Nat) (auth : Option Reg)
  | lock (l rank : Nat)
  | unlock (l : Nat)
  | spawn (c : Reg) (d : Nat)
  | join (c : Reg)
  | send (qid payload : Reg) (label channel : Nat) (released : Bool) (auth : Option Reg)
  | ask (qid : Reg)
  | take (m qid : Reg)
  | stop

end Gabbro.Core.Ref
