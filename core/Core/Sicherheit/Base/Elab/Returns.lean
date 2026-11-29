module

public import Core.Sicherheit.Base.Elab.Translation

@[expose] public section

namespace Gabbro.Core.Base

mutual

def BStmt.returns : BStmt result before after → Bool
  | .empty => false
  | .seq first second => first.returns || second.returns
  | .core form => form.returns
  | _ => false

def BCore.returns : BCore result before after → Bool
  | .ite _ yes no => yes.returns && no.returns
  | .variantMatch _ arms => arms.returns
  | .forever .. => true
  | .returnValue .. => true
  | .returnVoid .. => true
  | .returnOption .. => true
  | _ => false

def BBlock.returns : BBlock result before after → Bool
  | .done => false
  | .step first rest => first.returns || rest.returns

def BBraced.returns : BBraced result before → Bool
  | .braces body => body.returns

end

end Gabbro.Core.Base

namespace Gabbro.Core.Ast

open Gabbro.Core.Base

mutual

  def Stmt.toBaseReturns : (s : Stmt result before after) → (h : s.Translatable) →
      (s.toBase h).returns = s.returns
    | .letValue .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .assignVar .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .ret .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .ite condition yes no, h => by
      simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns, BBraced.returns]
      rw [yes.toBaseReturns h.1, no.toBaseReturns h.2]
    | .retVoid .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letMutable .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .directCall .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .bindDirect .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .whileBounded .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .forRange .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .tupleBind .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .assignField .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letMutableValue .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .variantMatch .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letOption .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .forever .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .retOption .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letRegion .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns]
    | .access form, _ => by
      cases form <;> simp only [Stmt.toBase, Stmt.returns, BStmt.returns, Access.toBase]
    | .emit .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns]
    | .release .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns]
    | .narrowElse .., _ => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]

  def Block.toBaseReturns : (b : Block result before after) → (h : b.Translatable) →
      (b.toBase h).returns = b.returns
    | .done, _ => by simp only [Block.toBase, Block.returns, BBlock.returns]
    | .step first rest, h => by
      simp only [Block.toBase, Block.returns, BBlock.returns]
      rw [first.toBaseReturns h.1, rest.toBaseReturns h.2]

  def BracedBlock.toBaseReturns : (b : BracedBlock result before) → (h : b.Translatable) →
      (b.toBase h).returns = b.returns
    | .braces body, h => by
      simp only [BracedBlock.toBase, BracedBlock.returns, BBraced.returns]
      rw [body.toBaseReturns h]

end

theorem toBase_returns (s : Stmt result before after) (h : s.Translatable) :
    (s.toBase h).returns = s.returns := s.toBaseReturns h

theorem toBase_scope (s : Stmt result before after) (h : s.Translatable) :
    ∃ t : BStmt result before after, t = s.toBase h := ⟨s.toBase h, rfl⟩

end Gabbro.Core.Ast
