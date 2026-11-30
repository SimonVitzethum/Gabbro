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

def BVariantArms.returns : BVariantArms result scope allowed labels payloads → Bool
  | .done => true
  | .nullary _ _ body rest | .payload _ _ _ body rest => body.returns && rest.returns
  | .wildcard body _ _ => body.returns

end

end Gabbro.Core.Base

namespace Gabbro.Core.Ast

open Gabbro.Core.Base

mutual

  def Stmt.toBaseReturns : (s : Stmt result before after) → s.toBase.returns = s.returns
    | .letValue .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .assignVar .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .ret .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .ite condition yes no => by
      simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns, BBraced.returns]
      rw [yes.toBaseReturns, no.toBaseReturns]
    | .retVoid .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letMutable .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .directCall .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .bindDirect .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .whileBounded .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .forRange .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .tupleBind .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .assignField .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letMutableValue .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .variantMatch _ arms => by
      simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
      rw [arms.toBaseReturns]
    | .letOption .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .forever .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .retOption .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]
    | .letRegion .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns]
    | .access form => by
      cases form <;> simp only [Stmt.toBase, Stmt.returns, BStmt.returns, Access.toBase]
    | .emit .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns]
    | .release .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns]
    | .narrowElse .. => by simp only [Stmt.toBase, Stmt.returns, BStmt.returns, BCore.returns]

  def Block.toBaseReturns : (b : Block result before after) → b.toBase.returns = b.returns
    | .done => by simp only [Block.toBase, Block.returns, BBlock.returns]
    | .step first rest => by
      simp only [Block.toBase, Block.returns, BBlock.returns]
      rw [first.toBaseReturns, rest.toBaseReturns]

  def BracedBlock.toBaseReturns : (b : BracedBlock result before) → b.toBase.returns = b.returns
    | .braces body => by
      simp only [BracedBlock.toBase, BracedBlock.returns, BBraced.returns]
      rw [body.toBaseReturns]

  def VariantArms.toBaseReturns : (arms : VariantArms result scope allowed labels payloads) →
      arms.toBase.returns = arms.returns
    | .done => by simp only [VariantArms.toBase, VariantArms.returns, BVariantArms.returns]
    | .nullary _ _ body rest => by
      simp only [VariantArms.toBase, VariantArms.returns, BVariantArms.returns]
      rw [body.toBaseReturns, rest.toBaseReturns]
    | .payload _ _ _ body rest => by
      simp only [VariantArms.toBase, VariantArms.returns, BVariantArms.returns]
      rw [body.toBaseReturns, rest.toBaseReturns]
    | .wildcard body _ _ => by
      simp only [VariantArms.toBase, VariantArms.returns, BVariantArms.returns]
      rw [body.toBaseReturns]

end

theorem toBase_returns (s : Stmt result before after) : s.toBase.returns = s.returns := s.toBaseReturns

theorem toBase_scope (s : Stmt result before after) :
    ∃ t : BStmt result before after, t = s.toBase := ⟨s.toBase, rfl⟩

end Gabbro.Core.Ast
