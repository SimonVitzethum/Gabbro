module

public import Core.Trusted.Proofs.Platform.BaseImpl.Base

@[expose] public section

namespace Gabbro.Core.Ref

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

end Gabbro.Core.Ref
