module

public import Core.Ast.Declaration.Types
public import Core.Ast.Declaration.FutureOwnershipPaths

@[expose] public section

namespace Gabbro.Core.Ast

open FutureOwnership

mutual

/-- Project the ownership effects of each statement. Existing value types,
expressions, and direct calls carry no futures. Future forms must contribute
their creation or consuming event here when registered. -/
def Stmt.futureFlow : Stmt result before after → Flow
  | .ret .. | .retVoid .. | .retOption .. => .exit
  | .ite _ yes no => .branch yes.futureFlow no.futureFlow
  | .narrowElse .. => .branch .skip .exit
  | .variantMatch _ arms => arms.futureFlow
  | .whileBounded _ _ _ _ _ body | .forRange _ _ _ _ _ _ body => .loop true body.futureFlow
  | .forever _ body => .loop false body.futureFlow
  | .letValue .. | .assignVar .. | .letMutable .. | .directCall .. | .bindDirect ..
  | .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption .. | .letRegion ..
  | .access .. | .emit .. | .release .. => .skip

def Block.futureFlow : Block result before after → Flow
  | .done => .skip
  | .step first rest => .seq first.futureFlow rest.futureFlow

def BracedBlock.futureFlow : BracedBlock result before → Flow
  | .braces body => body.futureFlow

def VariantArms.futureFlow : VariantArms result scope allowed labels payloads → Flow
  | .done => .unreachable
  | .nullary _ _ body rest | .payload _ _ _ body rest =>
      .branch body.futureFlow rest.futureFlow
  | .wildcard body _ _ => body.futureFlow

end

/-- Each declaration body has its own ownership state. -/
def UnitBody.futureFlows : UnitBody before after → List Flow
  | .done => []
  | .step (.function _ _ _ _ _ _ body _ _ _ _) rest => body.futureFlow :: rest.futureFlows
  | .step (.asyncFunction args) rest => args.1.body.futureFlow :: rest.futureFlows
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
      rest.futureFlows

def UnitBody.checkFutureOwnership (unit : UnitBody before after) : Bool :=
  unit.futureFlows.all Flow.check

mutual

/-- Existing future-free statements preserve the empty ownership state. -/
theorem Stmt.futureFlow_closed (statement : Stmt result before after) :
    statement.futureFlow.Closed :=
  match statement with
  | .ite _ yes no => yes.futureFlow_closed.branch no.futureFlow_closed
  | .narrowElse .. => Flow.closedSkip.branch Flow.closedExit
  | .variantMatch _ arms => arms.futureFlow_closed
  | .whileBounded _ _ _ _ _ body | .forRange _ _ _ _ _ _ body =>
    body.futureFlow_closed.loop true
  | .forever _ body => body.futureFlow_closed.loop false
  | .ret .. | .retVoid .. | .retOption .. => Flow.closedExit
  | .letValue .. | .assignVar .. | .letMutable .. | .directCall .. | .bindDirect ..
  | .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption .. | .letRegion ..
  | .access .. | .emit .. | .release .. => Flow.closedSkip

theorem Block.futureFlow_closed (block : Block result before after) :
    block.futureFlow.Closed :=
  match block with
  | .done => Flow.closedSkip
  | .step first rest => first.futureFlow_closed.seq rest.futureFlow_closed

theorem BracedBlock.futureFlow_closed (block : BracedBlock result before) :
    block.futureFlow.Closed :=
  match block with
  | .braces body => body.futureFlow_closed

theorem VariantArms.futureFlow_closed (arms : VariantArms result scope allowed labels payloads) :
    arms.futureFlow.Closed :=
  match arms with
  | .done => Flow.closedUnreachable
  | .nullary _ _ body rest | .payload _ _ _ body rest =>
    body.futureFlow_closed.branch rest.futureFlow_closed
  | .wildcard body _ _ => body.futureFlow_closed

end

theorem UnitBody.checkFutureOwnership_current (unit : UnitBody before after) :
    unit.checkFutureOwnership = true := by
  induction unit with
  | done => rfl
  | step declaration rest ih =>
    cases declaration with
    | function _ _ _ _ _ _ body _ _ _ _ =>
      change (body.futureFlow.check && rest.checkFutureOwnership) = true
      exact Bool.and_eq_true_iff.mpr
        ⟨(futureOwnershipComplete _).mpr body.futureFlow_closed, ih⟩
    | asyncFunction args =>
      change (args.1.body.futureFlow.check && rest.checkFutureOwnership) = true
      exact Bool.and_eq_true_iff.mpr
        ⟨(futureOwnershipComplete _).mpr args.1.body.futureFlow_closed, ih⟩
    | constant | record | tagged | table | effectGroup | environment => exact ih

end Gabbro.Core.Ast
