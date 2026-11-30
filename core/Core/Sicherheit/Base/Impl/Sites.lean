module

public import Core.Sicherheit.Base.Impl.Checked

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Program-point indices for the checked core fragment. A site is a syntactic occurrence inside a
    function body, together with the enclosing loops whose written invariants condition its
    verification condition. Nothing here is a witness or a run: the collectors are structural
    walks over the base tree. -/

/-- A loop occurrence: one written `whileMeasure` or `forRange` form. -/
inductive LoopSite where
  /-- A bounded loop with a written measure. -/
  | while {scope : Scope} {result : Option (Ty .value)}
      (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope) : LoopSite
  /-- A static range loop; its descent is carried by the frame's current index. -/
  | forRange {scope : Scope} {result : Option (Ty .value)}
      {low lowHi highLo high : Int}
      (name : Identifier) (ordinary : ordinaryLocal name)
      (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high))
      (staticLo : lo.static) (staticHi : hi.static)
      (body : BBraced result (rangeBinding name (min low high) (max high low) :: scope)) : LoopSite

namespace LoopSite

/-- The scope in which a loop's invariant is written. -/
def scope : LoopSite → Scope
  | .while (scope := s) _ _ _ => s
  | .forRange (scope := s) _ _ _ _ _ _ _ => s

end LoopSite

/-- One enclosing loop together with the binder prefix that leads from the site's scope to the
    loop's own scope. -/
structure EnclosingLoop (scope : Scope) where
  loop : LoopSite
  bs : List Binding
  eq : scope = bs ++ loop.scope

/-- A loop occurrence at a program point. -/
structure LoopOccurrence where
  loop : LoopSite
  enclosing : List (EnclosingLoop loop.scope)

/-- A division occurrence at a program point. -/
structure DivisionSite where
  scope : Scope
  ty : Ty .value
  expression : Expr scope ty
  enclosing : List (EnclosingLoop scope)

/-- An indirect call occurrence at a program point. -/
structure IndirectCallSite where
  scope : Scope
  lo : Int
  hi : Int
  target : Expr scope (.int lo hi)
  arguments : List (TypedExpr scope)
  enclosing : List (EnclosingLoop scope)

/-- Lift enclosing loops across a binder prefix. The equality witnesses that the outer scope of
    the site is the prefix added in front of the loop's own scope. -/
def liftEnclosing {before after : Scope} (enclosing : List (EnclosingLoop before))
    (bs : List Binding) (h : after = bs ++ before) : List (EnclosingLoop after) :=
  enclosing.map (fun e =>
    { loop := e.loop
      bs := bs ++ e.bs
      eq := calc
        after = bs ++ before := h
        _ = bs ++ (e.bs ++ e.loop.scope) := congrArg (fun s : Scope => bs ++ s) e.eq
        _ = (bs ++ e.bs) ++ e.loop.scope := (List.append_assoc _ _ _).symm })

/-! The three collectors. Each walks statements, blocks, braced bodies, core forms and variant
    arms; the enclosing list is extended at every scope change and at every loop form. -/

mutual

def BStmt.loops {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BStmt result before after → List LoopOccurrence
  | .empty => []
  | .seq first second =>
      BStmt.loops enclosing first ++
      BStmt.loops (liftEnclosing enclosing (BStmt.bindings first) (BStmt.bindings_append first)) second
  | .core form => BCore.loops enclosing form
  | _ => []

def BBlock.loops {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BBlock result before after → List LoopOccurrence
  | .done => []
  | .step first rest =>
      BStmt.loops enclosing first ++
      BBlock.loops (liftEnclosing enclosing (BStmt.bindings first) (BStmt.bindings_append first)) rest

def BBraced.loops {result : Option (Ty .value)} {before : Scope}
    (enclosing : List (EnclosingLoop before)) : BBraced result before → List LoopOccurrence
  | .braces block => BBlock.loops enclosing block

def BVariantArms.loops {result : Option (Ty .value)} {scope : Scope} {allow : Bool}
    {names : List Identifier} {payloads : List (Option (Ty .value))}
    (enclosing : List (EnclosingLoop scope)) :
    BVariantArms result scope allow names payloads → List LoopOccurrence
  | .done => []
  | .nullary _ _ body rest => BBraced.loops enclosing body ++ BVariantArms.loops enclosing rest
  | .payload (type := type) _ binder _ body rest =>
      BBraced.loops (liftEnclosing enclosing [payloadBinding binder type] rfl) body ++
        BVariantArms.loops enclosing rest
  | .wildcard body _ _ => BBraced.loops enclosing body

def BCore.loops {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BCore result before after → List LoopOccurrence
  | .whileMeasure condition measure body =>
      let loop : LoopSite := .while condition measure body
      ⟨loop, enclosing⟩ :: BBraced.loops enclosing body
  | .forRange name ordinary lo hi staticLo staticHi body =>
      let loop : LoopSite := .forRange name ordinary lo hi staticLo staticHi body
      let inner := liftEnclosing enclosing
        [rangeBinding name (min _ _) (max _ _)] rfl
      ⟨loop, enclosing⟩ :: BBraced.loops inner body
  | .ite _ yes no => BBraced.loops enclosing yes ++ BBraced.loops enclosing no
  | .variantMatch _ arms => BVariantArms.loops enclosing arms
  | .optionMatch (count := count) _ binder _ someBranch noneBranch =>
      BBraced.loops (liftEnclosing enclosing [⟨binder, indexType count, false, false, false⟩] rfl) someBranch ++
        BBraced.loops enclosing noneBranch
  | _ => []

end

mutual

def BStmt.divisions {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BStmt result before after → List DivisionSite
  | .empty => []
  | .seq first second =>
      BStmt.divisions enclosing first ++
      BStmt.divisions (liftEnclosing enclosing (BStmt.bindings first) (BStmt.bindings_append first)) second
  | .core form => BCore.divisions enclosing form
  | _ => []

def BBlock.divisions {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BBlock result before after → List DivisionSite
  | .done => []
  | .step first rest =>
      BStmt.divisions enclosing first ++
      BBlock.divisions (liftEnclosing enclosing (BStmt.bindings first) (BStmt.bindings_append first)) rest

def BBraced.divisions {result : Option (Ty .value)} {before : Scope}
    (enclosing : List (EnclosingLoop before)) : BBraced result before → List DivisionSite
  | .braces block => BBlock.divisions enclosing block

def BVariantArms.divisions {result : Option (Ty .value)} {scope : Scope} {allow : Bool}
    {names : List Identifier} {payloads : List (Option (Ty .value))}
    (enclosing : List (EnclosingLoop scope)) :
    BVariantArms result scope allow names payloads → List DivisionSite
  | .done => []
  | .nullary _ _ body rest => BBraced.divisions enclosing body ++ BVariantArms.divisions enclosing rest
  | .payload (type := type) _ binder _ body rest =>
      BBraced.divisions (liftEnclosing enclosing [payloadBinding binder type] rfl) body ++
        BVariantArms.divisions enclosing rest
  | .wildcard body _ _ => BBraced.divisions enclosing body

def BCore.divisions {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BCore result before after → List DivisionSite
  | .assign _ _ _ value _ =>
      [{ scope := before, ty := exprType value, expression := value, enclosing }]
  | .assignField _ _ _ _ _ _ value _ =>
      [{ scope := before, ty := exprType value, expression := value, enclosing }]
  | .variantMatch value arms =>
      { scope := before, ty := exprType value, expression := value, enclosing } ::
        BVariantArms.divisions enclosing arms
  | .whileMeasure _ _ body => BBraced.divisions enclosing body
  | .forRange name _ _ _ _ _ body =>
      BBraced.divisions (liftEnclosing enclosing [rangeBinding name (min _ _) (max _ _)] rfl) body
  | .ite _ yes no => BBraced.divisions enclosing yes ++ BBraced.divisions enclosing no
  | .optionMatch (count := count) _ binder _ someBranch noneBranch =>
      BBraced.divisions (liftEnclosing enclosing [⟨binder, indexType count, false, false, false⟩] rfl) someBranch ++
        BBraced.divisions enclosing noneBranch
  | _ => []

end

mutual

def BStmt.indirectCalls {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BStmt result before after → List IndirectCallSite
  | .empty => []
  | .seq first second =>
      BStmt.indirectCalls enclosing first ++
      BStmt.indirectCalls (liftEnclosing enclosing (BStmt.bindings first) (BStmt.bindings_append first)) second
  | .core form => BCore.indirectCalls enclosing form
  | _ => []

def BBlock.indirectCalls {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BBlock result before after → List IndirectCallSite
  | .done => []
  | .step first rest =>
      BStmt.indirectCalls enclosing first ++
      BBlock.indirectCalls (liftEnclosing enclosing (BStmt.bindings first) (BStmt.bindings_append first)) rest

def BBraced.indirectCalls {result : Option (Ty .value)} {before : Scope}
    (enclosing : List (EnclosingLoop before)) : BBraced result before → List IndirectCallSite
  | .braces block => BBlock.indirectCalls enclosing block

def BVariantArms.indirectCalls {result : Option (Ty .value)} {scope : Scope} {allow : Bool}
    {names : List Identifier} {payloads : List (Option (Ty .value))}
    (enclosing : List (EnclosingLoop scope)) :
    BVariantArms result scope allow names payloads → List IndirectCallSite
  | .done => []
  | .nullary _ _ body rest =>
      BBraced.indirectCalls enclosing body ++ BVariantArms.indirectCalls enclosing rest
  | .payload (type := type) _ binder _ body rest =>
      BBraced.indirectCalls (liftEnclosing enclosing [payloadBinding binder type] rfl) body ++
        BVariantArms.indirectCalls enclosing rest
  | .wildcard body _ _ => BBraced.indirectCalls enclosing body

def BCore.indirectCalls {result : Option (Ty .value)} {before after : Scope}
    (enclosing : List (EnclosingLoop before)) : BCore result before after → List IndirectCallSite
  | .callIndirect target arguments =>
      [{ scope := before, lo := intLo (exprType target), hi := intHi (exprType target),
         target, arguments, enclosing }]
  | .whileMeasure _ _ body => BBraced.indirectCalls enclosing body
  | .forRange name _ _ _ _ _ body =>
      BBraced.indirectCalls (liftEnclosing enclosing [rangeBinding name (min _ _) (max _ _)] rfl) body
  | .ite _ yes no => BBraced.indirectCalls enclosing yes ++ BBraced.indirectCalls enclosing no
  | .variantMatch _ arms => BVariantArms.indirectCalls enclosing arms
  | .optionMatch (count := count) _ binder _ someBranch noneBranch =>
      BBraced.indirectCalls (liftEnclosing enclosing [⟨binder, indexType count, false, false, false⟩] rfl) someBranch ++
        BBraced.indirectCalls enclosing noneBranch
  | _ => []

end

/-- The sites of a function body. -/
def BFunction.loopSites (fn : BFunction) : List LoopOccurrence := BBraced.loops [] fn.body

def BFunction.divisionSites (fn : BFunction) : List DivisionSite := BBraced.divisions [] fn.body

def BFunction.indirectSites (fn : BFunction) : List IndirectCallSite := BBraced.indirectCalls [] fn.body

end Gabbro.Core.Base.Impl

end
