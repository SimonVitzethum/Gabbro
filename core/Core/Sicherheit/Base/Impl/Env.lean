module

public import Core.Sicherheit.Base.Unit
public import Core.Ast.Semantik.Auswertung

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast

/-- The status of a base machine: running, finished with an optional returned value, or held at a
    named reason. The reason type is the model's `Abschluss`, so an error step never gets stuck. -/
inductive BStatus where
  | running : BStatus
  | done (value : Option (Sigma Wert)) : BStatus
  | held (reason : Gabbro.Core.Ast.Semantik.Abschluss) : BStatus

/-- The carrier count carried by an option initializer. -/
def optionCount {scope : Scope} {count : Nat} (_value : OptionInitializer scope count) : Nat := count

/-- Add one de Bruijn level to a local reference through a concrete prefix of binders. -/
def Local.liftThrough (bs : List Binding) {scope : Scope} {ty : Ty .value}
    (ref : Local scope ty) : Local (bs ++ scope) ty :=
  match bs with
  | [] => ref
  | _ :: rest => .there (Local.liftThrough rest ref)

/-- Bind the newest local of an extended environment to a value, keeping all older values. -/
def Umgebung.erweitere {scope : Scope} (env : Umgebung scope) (binding : Binding)
    (value : Wert binding.type) : Umgebung (binding :: scope) :=
  fun {ty} ref =>
    match ref with
    | .here => value
    | .there older => env older

/-- Restrict an environment to the scope below a concrete binder prefix. -/
def Umgebung.schrumpfe (bs : List Binding) {scope : Scope}
    (env : Umgebung (bs ++ scope)) : Umgebung scope :=
  fun {ty} ref => env (Local.liftThrough bs ref)

/-- Overwrite one local at its de Bruijn index; every other value is unchanged. -/
def Umgebung.update {scope : Scope} {ty : Ty .value} (ref : Local scope ty)
    (value : Wert ty) (env : Umgebung scope) : Umgebung scope :=
  match ref with
  | .here => fun {other} target =>
      match target with
      | .here => value
      | .there older => env (.there older)
  | .there ref' =>
      let tailEnv : Umgebung _ := fun {t} r => env (.there r)
      fun {other} target =>
        match target with
        | .here => env .here
        | .there older => Umgebung.update ref' value tailEnv older
termination_by ref.index

mutual

/-- Every statement's net binder prefix; a braced body ends in these binders over its entry scope. -/
def BStmt.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BStmt result before after → List Binding
  | _, _, .empty => []
  | _, _, .seq first second => BStmt.bindings first ++ BStmt.bindings second
  | _, _, .core form => BCore.bindings form
  | _, _, .memory form => BMemory.bindings form
  | _, _, .concurrency form => BConcurrency.bindings form
  | _, _, .external form => BExternal.bindings form
  | _, _, .security form => BSecurity.bindings form

/-- Every block's net binder prefix. -/
def BBlock.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BBlock result before after → List Binding
  | _, _, .done => []
  | _, _, .step first rest => BStmt.bindings first ++ BBlock.bindings rest

/-- Every core form's net binder prefix. -/
def BCore.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BCore result before after → List Binding
  | _, _, .letImmutable name ty => [⟨name, ty, false, false, false⟩]
  | _, _, .letMutable name _ written _ _ _ => [written.binding name true false]
  | _, _, .letMutableValue name ty => [⟨name, ty, true, false, false⟩]
  | _, _, .assign .. | _, _, .assignField .. | _, _, .ite .. | _, _, .variantMatch ..
  | _, _, .optionMatch .. | _, _, .whileMeasure .. | _, _, .forRange .. | _, _, .forever ..
  | _, _, .callDirect .. | _, _, .callIndirect .. | _, _, .returnValue ..
  | _, _, .returnVoid .. | _, _, .break .. => []
  | _, _, .letTuple pattern _ _ _ => pattern.bindings _
  | _, _, .letOption _ name _ _ _ value => [⟨name, indexOptionType (optionCount value), false, false, false⟩]

/-- Every memory form's net binder prefix. -/
def BMemory.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BMemory result before after → List Binding
  | _, _, .letRegion name _ _ _ _ _ init => [⟨name, init.type, false, false, false⟩]
  | _, _, .allocRegion name => [⟨name, .ownedRegion, false, false, false⟩]
  | _, _, .freeRegion .. | _, _, .store .. | _, _, .fence .. | _, _, .publish ..
  | _, _, .grant .. | _, _, .lend .. | _, _, .takeBack .. => []
  | _, _, .load name _ written => [written.binding name false false]
  | _, _, .swap name _ written => [written.binding name false false]
  | _, _, .cas name _ written => [written.binding name false false]
  | _, _, .fetchAdd name _ written => [written.binding name false false]
  | _, _, .confirm name _ written => [written.binding name false false]

/-- Every concurrency form's net binder prefix. -/
def BConcurrency.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BConcurrency result before after → List Binding
  | _, _, .lockAcquire .. | _, _, .lockRelease .. | _, _, .waitCondition .. => []
  | _, _, .spawn name ty => [⟨name, ty, false, false, false⟩]
  | _, _, .join _ _ name _ written => [written.binding name false false]

/-- Every outside form's net binder prefix. -/
def BExternal.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BExternal result before after → List Binding
  | _, _, .ask _ _ name _ written => [written.binding name false false]
  | _, _, .deviceRead _ _ _ name _ written => [written.binding name false false]
  | _, _, .deviceFallibleRead _ _ _ name _ written => [written.binding name false false]
  | _, _, .map space _ _ name => [⟨name, .address space, false, false, false⟩]
  | _, _, .protectedRead _ _ name _ written => [written.binding name false false]
  | _, _, .clockRead name _ written => [written.binding name false false]
  | _, _, .consumeAnswer .. | _, _, .emit .. | _, _, .release .. | _, _, .deviceWrite ..
  | _, _, .deviceTransition .. | _, _, .deviceConsume .. | _, _, .deviceLend ..
  | _, _, .deviceTakeBack .. | _, _, .unmap .. | _, _, .protect .. | _, _, .flush ..
  | _, _, .stateDecl .. | _, _, .jump .. | _, _, .jumpLong .. | _, _, .entryDecl ..
  | _, _, .waitInterrupt .. | _, _, .stopCore .. | _, _, .suspendSystem
  | _, _, .suspendCore .. | _, _, .resumeArrival .. | _, _, .persist ..
  | _, _, .redundantCompare .. | _, _, .lane .. | _, _, .barrier ..
  | _, _, .specialCell .. => []

/-- Every safety form's net binder prefix. -/
def BSecurity.bindings : {result : Option (Ty .value)} → {before after : Scope} →
    BSecurity result before after → List Binding
  | _, _, .keyCreate name _ written => [written.binding name false false]
  | _, _, .nonceCreate name _ written => [written.binding name false false]
  | _, _, .wrap name _ _ _ _ _ written => [written.binding name false false]
  | _, _, .attest name _ written => [written.binding name false false]
  | _, _, .measure .. | _, _, .eraseHigh .. => []

end

/-- The carrier count carried by an option initializer. -/
def optionCount {scope : Scope} {count : Nat} (_value : OptionInitializer scope count) : Nat := count

/-- The binder prefix of a braced body and the resulting scope identity. -/
def BBraced.bindings : {result : Option (Ty .value)} → {before : Scope} →
    BBraced result before → List Binding
  | _, _, .braces body => BBlock.bindings body

mutual

theorem BBlock.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) : after = BBlock.bindings block ++ before := by
  induction block with
  | done => rfl
  | step first rest ih =>
      rw [BBlock.bindings, List.append_assoc]
      rw [← ih]
      exact congrArg (fun scope => BStmt.bindings first ++ scope) (BStmt.bindings_append first)

theorem BStmt.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) : after = BStmt.bindings stmt ++ before := by
  cases stmt with
  | empty => rfl
  | seq first second =>
      rw [BStmt.bindings, List.append_assoc]
      rw [BStmt.bindings_append second]
      exact congrArg (fun scope => BStmt.bindings first ++ scope) (BStmt.bindings_append first)
  | core form => exact BCore.bindings_append form
  | memory form => exact BMemory.bindings_append form
  | concurrency form => exact BConcurrency.bindings_append form
  | external form => exact BExternal.bindings_append form
  | security form => exact BSecurity.bindings_append form

theorem BCore.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) : after = BCore.bindings form ++ before := by
  cases form with
  | letImmutable => rfl
  | letMutable => rfl
  | letMutableValue => rfl
  | assign => rfl
  | assignField => rfl
  | ite => rfl
  | variantMatch => rfl
  | optionMatch => rfl
  | whileMeasure => rfl
  | forRange => rfl
  | forever => rfl
  | callDirect => rfl
  | callIndirect => rfl
  | returnValue => rfl
  | returnVoid => rfl
  | break => rfl
  | letTuple => rfl
  | letOption => rfl

theorem BMemory.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BMemory result before after) : after = BMemory.bindings form ++ before := by
  cases form <;> simp only [BMemory.bindings] <;> rfl

theorem BConcurrency.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BConcurrency result before after) : after = BConcurrency.bindings form ++ before := by
  cases form <;> simp only [BConcurrency.bindings] <;> rfl

theorem BExternal.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BExternal result before after) : after = BExternal.bindings form ++ before := by
  cases form <;> simp only [BExternal.bindings] <;> rfl

theorem BSecurity.bindings_append {result : Option (Ty .value)} {before after : Scope}
    (form : BSecurity result before after) : after = BSecurity.bindings form ++ before := by
  cases form <;> simp only [BSecurity.bindings] <;> rfl

end

end Gabbro.Core.Base.Impl
