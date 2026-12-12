module

public import Core.Trusted.Code

/-
  The base calculus, syntax and pure evaluation (PERFECT-MODEL §3.1, step M4): a structured
  kernel language over the three register files of machine A (`Ctl.reg`, `Ctl.cap`,
  `Ctl.msg`), intrinsically typed by register file. This tranche covers the constructs the
  instruction machine already executes: assignment, branching, bounded loops, allocation and
  release, atomic accesses, locks, spawn and join, questions and answers, and stopping. It is
  syntax and evaluation only — no machine: the `Impl` rules over this syntax are stated per
  machine (A here, B as the axiomatic reading, and S as the image machine, whose refinement
  is the security-critical one), and `Den` over the same syntax comes with them. A loop
  carries its fuel as a constant bound in this skeleton (the measure expression enters with
  the next tranche); `alloc` carries its layout as the instruction does.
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
  | handleVar (r : Reg) : BaseExpr .handle
  | msgVar (r : Reg) : BaseExpr .msg

/-- Evaluation of a pure expression in a control state: reads only, no step, no effect. -/
def BaseExpr.eval {ty : BaseTy} (l : Ctl) : BaseExpr ty → BaseTy.Value ty
  | .const n => n
  | .var r => l.reg r
  | .binop o a b => ArithOp.eval o (BaseExpr.eval l a) (BaseExpr.eval l b)
  | .msgPayload r => (l.msg r).map Msg.payload |>.getD 0
  | .handleVar r => l.cap r
  | .msgVar r => l.msg r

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

theorem BaseExpr.eval_handleVar {l : Ctl} {r : Reg} :
    BaseExpr.eval l (.handleVar r) = l.cap r :=
  rfl

theorem BaseExpr.eval_msgVar {l : Ctl} {r : Reg} :
    BaseExpr.eval l (.msgVar r) = l.msg r :=
  rfl

/-- A statement of the base calculus (first tranche): structured control over the constructs
    the instruction machine executes. -/
inductive Base where
  | skip
  | seq (a b : Base)
  | assign (r : Reg) (e : BaseExpr .word)
  | assignCap (r : Reg) (e : BaseExpr .handle)
  | branch (c : BaseExpr .word) (t e : Base)
  | loop (fuel : Nat) (body : Base)
  | alloc (k size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat))
      (exec : Bool)
  | free (k : Reg)
  | load (r k off : Reg) (order : Order) (ty width : Nat)
  | store (k off v : Reg) (order : Order) (ty width : Nat) (auth : Option Reg)
  | lock (l rank : Nat)
  | unlock (l : Nat)
  | spawn (c d : Reg)
  | join (c : Reg)
  | send (qid payload : Reg) (label channel : Nat) (released : Bool) (auth : Option Reg)
  | ask (qid : Reg)
  | take (m qid : Reg)
  | stop

end Gabbro.Core.Ref
