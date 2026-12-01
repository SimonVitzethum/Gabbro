module

public import Core.Ast.Tree.Statement
public import Mathlib.Data.Finset.Image

@[expose] public section

namespace Gabbro.Core.Ast

mutual

/-- Local stack positions read when evaluating an expression. -/
def Expr.readLocals : Expr scope type → Finset Nat
  | .variable ref .. | .optionIsSome ref .. => {ref.index}
  | .binary _ a b | .div a b _ | .compare _ a b | .logic _ a b
  | .arrayIndex a b .. | .textConcat a b | .textIndex a b => a.readLocals ∪ b.readLocals
  | .neg a | .not a | .tupleField a _ | .recordField a .. | .textLength a => a.readLocals
  | .substring a b c => a.readLocals ∪ b.readLocals ∪ c.readLocals
  | .arrayValue items .. => items.readLocals
  | .tupleValue a b items => a.readLocals ∪ b.readLocals ∪ items.readLocals
  | .recordValue _ items .. => items.readLocals
  | .variantValue _ _ _ _ _ _ payload => payload.readLocals
  | .lit .. | .trueLit | .falseLit | .negativeLit .. | .textLiteral .. => ∅

def ExprItems.readLocals : ExprItems scope types → Finset Nat
  | .empty => ∅
  | .next value rest => value.readLocals ∪ rest.readLocals

def LabeledItems.readLocals : LabeledItems scope labels types → Finset Nat
  | .empty => ∅
  | .next _ value rest => value.readLocals ∪ rest.readLocals

def CasePayload.readLocals : CasePayload scope type → Finset Nat
  | .nullary _ => ∅
  | .value value => value.readLocals

end

def DirectCall.readLocals (call : DirectCall scope) : Finset Nat :=
  call.args.foldl (fun reads arg => reads ∪ arg.2.readLocals) ∅

def OptionInitializer.readLocals : OptionInitializer scope count → Finset Nat
  | .absent => ∅
  | .present value _ => value.readLocals

def Access.readLocals : Access before after → Finset Nat
  | .load _ _ _ _ region _ _ index _ | .erwarte _ _ _ _ region _ _ index _ _ =>
    insert region.index index.readLocals
  | .store region _ _ index value _ | .swap _ _ _ _ region _ _ index value _
  | .holeUndAddiere _ _ _ _ region _ _ index value _ | .veroeffentliche region _ _ index value _ =>
    insert region.index (index.readLocals ∪ value.readLocals)
  | .vergleicheTausche _ _ _ _ region _ _ index expected value _ =>
    insert region.index (index.readLocals ∪ expected.readLocals ∪ value.readLocals)
  | .zaun _ => ∅

/-- Discard newly bound positions and renumber the surviving outer positions. -/
def dropLocalBindings (n : Nat) (live : Finset Nat) : Finset Nat :=
  (live.filter (fun i => n ≤ i)).image (fun i => i - n)

mutual

/-- Backward liveness for the structured source continuation. Branches account
    for both successors. An assignment to a whole local ends the lifetime of
    its old value, while assigning a field still reads the old record. -/
def Stmt.liveBefore (statement : Stmt result before after) (liveAfter : Finset Nat) : Finset Nat :=
  let outerAfter := dropLocalBindings (after.length - before.length) liveAfter
  match statement with
  | .letValue _ _ value | .letMutableValue _ _ value | .letMutable _ _ _ _ value _
  | .tupleBind _ _ _ value => value.readLocals ∪ outerAfter
  | .assignVar ref _ _ value _ => value.readLocals ∪ liveAfter.erase ref.index
  | .assignField ref _ _ _ _ _ value _ => insert ref.index (value.readLocals ∪ liveAfter)
  | .ret _ value _ => value.readLocals
  | .retVoid _ => ∅
  | .retOption _ value => value.readLocals
  | .ite condition yes no => condition.readLocals ∪ yes.liveBefore liveAfter ∪ no.liveBefore liveAfter
  | .variantMatch value arms => value.readLocals ∪ arms.liveBefore liveAfter
  | .directCall call | .bindDirect _ _ _ _ call => call.readLocals ∪ outerAfter
  | .letOption _ _ _ _ _ value => value.readLocals ∪ outerAfter
  | .letRegion _ _ region .. => insert region.index outerAfter
  | .whileBounded condition bound _ _ _ body =>
    condition.readLocals ∪ bound.readLocals ∪ body.liveBefore ∅ ∪ liveAfter
  | .forRange _ _ lo hi _ _ body =>
    lo.readLocals ∪ hi.readLocals ∪ dropLocalBindings 1 (body.liveBefore ∅) ∪ liveAfter
  | .forever _ body => body.liveBefore ∅
  | .access form => form.readLocals ∪ outerAfter
  | .emit _ value _ => insert value.index liveAfter
  | .release _ value _ _ _ => insert value.index liveAfter
  | .narrowElse source _ _ _ _ _ failure =>
    let failureReads := match failure with
      | .void _ => ∅
      | .value _ payload _ => payload.readLocals
    insert source.index (failureReads ∪ outerAfter)

def Block.liveBefore (block : Block result before after) (liveAfter : Finset Nat) : Finset Nat :=
  match block with
  | .done => liveAfter
  | .step first rest => first.liveBefore (rest.liveBefore liveAfter)

def BracedBlock.liveBefore : BracedBlock result before → Finset Nat → Finset Nat
  | @BracedBlock.braces _ _ after block, liveAfter =>
    block.liveBefore (liveAfter.image (· + (after.length - before.length)))

def VariantArms.liveBefore :
    VariantArms result scope allowed labels payloads → Finset Nat → Finset Nat
  | .done, _ => ∅
  | .nullary _ _ body rest, liveAfter => body.liveBefore liveAfter ∪ rest.liveBefore liveAfter
  | .payload _ _ _ body rest, liveAfter =>
    dropLocalBindings 1 (body.liveBefore (liveAfter.image (· + 1))) ∪ rest.liveBefore liveAfter
  | .wildcard body _ _, liveAfter => body.liveBefore liveAfter

end

/-- The mask follows runtime stack order, including positions kept as holes
    when rebuilding the lexical stack after suspension. -/
def Block.suspensionMask (continuation : Block result before after) (liveAfter : Finset Nat) : List Bool :=
  (List.range before.length).map (fun i => decide (i ∈ continuation.liveBefore liveAfter))

end Gabbro.Core.Ast
