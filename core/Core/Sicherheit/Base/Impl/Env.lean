module

public import Core.Sicherheit.Base.Unit
public import Core.Ast.Semantik.Auswertung

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast

/-- The carrier count carried by an option initializer. -/
def optionCount {scope : Scope} {count : Nat} (_value : OptionInitializer scope count) : Nat := count

/-- The status of a base machine: running, finished with an optional returned value, or held at a
    named reason. The reason type is the model's `Abschluss`, so an error step never gets stuck. -/
inductive BStatus where
  | running : BStatus
  | done (value : Option (Sigma fun ty : Ty .value => Wert ty)) : BStatus
  | held (reason : Gabbro.Core.Ast.Semantik.Abschluss) : BStatus

/-- The value type index of an expression, recovered from its typed tree. -/
def exprType {scope : Scope} {ty : Ty .value} (_value : Expr scope ty) : Ty .value := ty

/-- The component types of a tuple-valued expression. -/
def tupleTypes {scope : Scope} {types : List (Ty .value)}
    (_value : Expr scope (tupleType types)) : List (Ty .value) := types

/-- Add one de Bruijn level to a local reference through a concrete prefix of binders. -/
def Local.liftThrough (bs : List Binding) {scope : Scope} {ty : Ty .value}
    (ref : Local scope ty) : Local (bs ++ scope) ty :=
  match bs with
  | [] => ref
  | _ :: rest => .there (Local.liftThrough rest ref)

/-- Bind the newest local of an extended environment to a value, keeping all older values. -/
def Umgebung.erweitere {scope : Scope} (env : Umgebung scope) (binding : Binding)
    (value : Wert binding.type) : Umgebung (binding :: scope) :=
  fun {ty : Ty .value} (ref : Local (binding :: scope) ty) =>
    match ref with
    | .here => value
    | .there older => env older

/-- Restrict an environment to the scope below a concrete binder prefix. -/
def Umgebung.schrumpfe (bs : List Binding) {scope : Scope}
    (env : Umgebung (bs ++ scope)) : Umgebung scope :=
  fun {ty : Ty .value} (ref : Local scope ty) => env (Local.liftThrough bs ref)

/-- Overwrite one local at its de Bruijn index; every other value is unchanged. A type witness
    equal to the reference type and an equal index identify the exact slot. -/
def Umgebung.update {scope : Scope} {ty : Ty .value} (ref : Local scope ty)
    (value : Wert ty) (env : Umgebung scope) : Umgebung scope :=
  fun {other : Ty .value} (target : Local scope other) =>
    if h : other = ty then
      if hi : target.index = ref.index then
        cast (congrArg Wert h.symm) value
      else env target
    else env target

mutual

/-- Every statement's net binder prefix, newest binder first (scope order). -/
def BStmt.bindings {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) : List Binding :=
  match stmt with
  | .empty => []
  | .seq first second => BStmt.bindings second ++ BStmt.bindings first
  | .core form => BCore.bindings form
  | .memory form => BMemory.bindings form
  | .concurrency form => BConcurrency.bindings form
  | .external form => BExternal.bindings form
  | .security form => BSecurity.bindings form

/-- Every block's net binder prefix, newest binder first. -/
def BBlock.bindings {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) : List Binding :=
  match block with
  | .done => []
  | .step first rest => BBlock.bindings rest ++ BStmt.bindings first

/-- Every core form's net binder prefix. -/
def BCore.bindings {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) : List Binding :=
  match form with
  | .letImmutable name _ value => [⟨name, exprType value, false, false, false⟩]
  | .letMutable name _ written _ _ _ => [written.binding name true false]
  | .letMutableValue name _ value => [⟨name, exprType value, true, false, false⟩]
  | .assign .. | .assignField .. | .ite .. | .variantMatch ..
  | .optionMatch .. | .whileMeasure .. | .forRange .. | .forever ..
  | .callDirect .. | .callIndirect .. | .returnValue ..
  | .returnVoid .. | .break .. | .returnOption .. => []
  | .letTuple pattern _ _ value => pattern.bindings (tupleTypes value)
  | .letOption mutable name _ _ _ value =>
      [⟨name, indexOptionType (optionCount value), mutable, false, false⟩]
  | .bindCall name _ written _ _ => [written.binding name false false]
  | .narrowElse source _ _ lower upper _ _ => [narrowBinding source lower upper]

/-- Every memory form's net binder prefix. -/
def BMemory.bindings {result : Option (Ty .value)} {before after : Scope}
    (form : BMemory result before after) : List Binding :=
  match form with
  | .letRegion name _ _ _ _ init => [⟨name, init.type, false, false, false⟩]
  | .allocRegion name .. => [⟨name, .ownedRegion, false, false, false⟩]
  | .freeRegion .. | .store .. | .fence .. | .publish ..
  | .grant .. | .lend .. | .takeBack .. => []
  | .load name _ written .. => [written.binding name false false]
  | .swap name _ written .. => [written.binding name false false]
  | .cas name _ written .. => [written.binding name false false]
  | .fetchAdd name _ written .. => [written.binding name false false]
  | .confirm name _ written .. => [written.binding name false false]

/-- Every concurrency form's net binder prefix. -/
def BConcurrency.bindings {result : Option (Ty .value)} {before after : Scope}
    (form : BConcurrency result before after) : List Binding :=
  match form with
  | .lockAcquire .. | .lockRelease .. | .waitCondition .. => []
  | .spawn .. => []
  | .join _ _ name _ written .. => [written.binding name false false]

/-- Every outside form's net binder prefix. -/
def BExternal.bindings {result : Option (Ty .value)} {before after : Scope}
    (form : BExternal result before after) : List Binding :=
  match form with
  | .ask _ _ name _ written .. => [written.binding name false false]
  | .deviceRead _ _ _ name _ written .. => [written.binding name false false]
  | .deviceFallibleRead _ _ _ name _ written .. => [written.binding name false false]
  | .map space _ _ name .. => [⟨name, .address space, false, false, false⟩]
  | .protectedRead _ _ name _ written .. => [written.binding name false false]
  | .clockRead name _ written .. => [written.binding name false false]
  | .consumeAnswer .. | .emit .. | .release .. | .deviceWrite ..
  | .deviceTransition .. | .deviceConsume .. | .deviceLend ..
  | .deviceTakeBack .. | .unmap .. | .protect .. | .flush ..
  | .stateDecl .. | .jump .. | .jumpLong .. | .entryDecl ..
  | .waitInterrupt .. | .stopCore .. | .suspendSystem
  | .suspendCore .. | .resumeArrival .. | .persist ..
  | .redundantCompare .. | .lane .. | .barrier ..
  | .specialCell .. => []

/-- Every safety form's net binder prefix. -/
def BSecurity.bindings {result : Option (Ty .value)} {before after : Scope}
    (form : BSecurity result before after) : List Binding :=
  match form with
  | .keyCreate name _ written .. => [written.binding name false false]
  | .nonceCreate name _ written .. => [written.binding name false false]
  | .wrap name _ _ _ _ _ written .. => [written.binding name false false]
  | .attest name _ written .. => [written.binding name false false]
  | .measure .. | .eraseHigh .. => []

end

/-- The binder prefix of a braced body. -/
def BBraced.bindings {result : Option (Ty .value)} {before : Scope}
    (body : BBraced result before) : List Binding :=
  match body with
  | .braces block => BBlock.bindings block

mutual

theorem BBlock.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) : after = BBlock.bindings block ++ before :=
  match block with
  | .done => rfl
  | .step first rest =>
      let h1 := BStmt.bindings_append first
      let h2 := BBlock.bindings_append rest
      calc
        after = BBlock.bindings rest ++ _ := h2
        _ = BBlock.bindings rest ++ (BStmt.bindings first ++ before) :=
          congrArg (fun s : Scope => BBlock.bindings rest ++ s) h1
        _ = (BBlock.bindings rest ++ BStmt.bindings first) ++ before :=
          (List.append_assoc _ _ _).symm

theorem BStmt.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) : after = BStmt.bindings stmt ++ before :=
  match stmt with
  | .empty => rfl
  | .seq first second =>
      let h1 := BStmt.bindings_append first
      let h2 := BStmt.bindings_append second
      calc
        after = BStmt.bindings second ++ _ := h2
        _ = BStmt.bindings second ++ (BStmt.bindings first ++ before) :=
          congrArg (fun s : Scope => BStmt.bindings second ++ s) h1
        _ = (BStmt.bindings second ++ BStmt.bindings first) ++ before :=
          (List.append_assoc _ _ _).symm
  | .core form => BCore.bindings_append form
  | .memory form => BMemory.bindings_append form
  | .concurrency form => BConcurrency.bindings_append form
  | .external form => BExternal.bindings_append form
  | .security form => BSecurity.bindings_append form

theorem BCore.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) : after = BCore.bindings form ++ before := by
  cases form <;> simp only [BCore.bindings, optionCount] <;> rfl

theorem BMemory.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BMemory result before after) : after = BMemory.bindings form ++ before := by
  cases form <;> simp only [BMemory.bindings, optionCount] <;> rfl

theorem BConcurrency.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BConcurrency result before after) : after = BConcurrency.bindings form ++ before := by
  cases form <;> simp only [BConcurrency.bindings, optionCount] <;> rfl

theorem BExternal.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BExternal result before after) : after = BExternal.bindings form ++ before := by
  cases form <;> simp only [BExternal.bindings, optionCount] <;> rfl

theorem BSecurity.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BSecurity result before after) : after = BSecurity.bindings form ++ before := by
  cases form <;> simp only [BSecurity.bindings, optionCount] <;> rfl

end

end Gabbro.Core.Base.Impl
