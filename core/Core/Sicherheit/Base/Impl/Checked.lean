module

public import Core.Sicherheit.Base.Impl.Step

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Decidable syntactic local rules of the checked core fragment. A `break` must stand below a
    matching label, and every direct call must name a function of the unit with fitting parameter
    types. Both are Boolean walks over the structured tree, computed by the checker; neither is a
    verification condition. -/

mutual

/-- Whether every `break` of a statement has an enclosing label. Only core forms carry structured
    bodies in this first stage; other form families are opaque here. -/
def BStmt.breakLabelsOk {result : Option (Ty .value)} (labels : List Identifier)
    {before after : Scope} (stmt : BStmt result before after) : Bool :=
  match stmt with
  | .empty => true
  | .seq first second => BStmt.breakLabelsOk labels first &&
      BStmt.breakLabelsOk labels second
  | .core form => BCore.breakLabelsOk labels form
  | .memory _ | .concurrency _ | .external _ | .security _ => true

/-- Whether every `break` of a block has an enclosing label. -/
def BBlock.breakLabelsOk {result : Option (Ty .value)} (labels : List Identifier)
    {before after : Scope} (block : BBlock result before after) : Bool :=
  match block with
  | .done => true
  | .step first rest => BStmt.breakLabelsOk labels first &&
      BBlock.breakLabelsOk labels rest

/-- Whether every `break` of a braced body has an enclosing label. -/
def BBraced.breakLabelsOk {result : Option (Ty .value)} (labels : List Identifier) {before : Scope}
    (body : BBraced result before) : Bool :=
  match body with
  | .braces block => BBlock.breakLabelsOk labels block

/-- Whether every `break` of the variant arms has an enclosing label. -/
def BVariantArms.breakLabelsOk {result : Option (Ty .value)} (labels : List Identifier)
    {scope : Scope} {allow : Bool} {names : List Identifier}
    {payloads : List (Option (Ty .value))}
    (arms : BVariantArms result scope allow names payloads) : Bool :=
  match arms with
  | .done => true
  | .nullary _ _ body rest => BBraced.breakLabelsOk labels body &&
      BVariantArms.breakLabelsOk labels rest
  | .payload _ _ _ body rest => BBraced.breakLabelsOk labels body &&
      BVariantArms.breakLabelsOk labels rest
  | .wildcard body _ _ => BBraced.breakLabelsOk labels body

/-- Whether every `break` of a core form has an enclosing label. A labelled `forever` extends the
    label list for its body; an unlabelled one leaves it unchanged. A `break` is admissible exactly
    when its label occurs in the list of enclosing marks. -/
def BCore.breakLabelsOk {result : Option (Ty .value)} (labels : List Identifier)
    {before after : Scope} (form : BCore result before after) : Bool :=
  match form with
  | .ite _ yes no => BBraced.breakLabelsOk labels yes &&
      BBraced.breakLabelsOk labels no
  | .variantMatch _ arms => BVariantArms.breakLabelsOk labels arms
  | .optionMatch _ _ _ someBranch noneBranch =>
      BBraced.breakLabelsOk labels someBranch && BBraced.breakLabelsOk labels noneBranch
  | .whileMeasure _ _ body => BBraced.breakLabelsOk labels body
  | .forRange _ _ _ _ _ _ body => BBraced.breakLabelsOk labels body
  | .forever label body =>
      BBraced.breakLabelsOk
        (match label with | some l => l :: labels | none => labels) body
  | .break label => labels.any (fun enclosing => enclosing.val == label.val)
  | _ => true

end

/-- A braced body is break-scoped when every written break finds an enclosing label. This is a
    decidable fact about the tree, not a premise of the acceptance theorems. -/
def breakScoped {result : Option (Ty .value)} {scope : Scope} (body : BBraced result scope) : Prop :=
  BBraced.breakLabelsOk [] body = true

/-- An unlabelled `forever` adds no mark to the label list; a labelled one adds exactly its label. -/
theorem forever_none_label_unchanged {result : Option (Ty .value)} {scope : Scope}
    (body : BBraced result scope) :
    BCore.breakLabelsOk [] (.forever none body) = BBraced.breakLabelsOk [] body :=
  rfl

theorem forever_some_label_added {result : Option (Ty .value)} {scope : Scope}
    (label : Identifier) (body : BBraced result scope) :
    BCore.breakLabelsOk [] (.forever (some label) body) = BBraced.breakLabelsOk [label] body :=
  rfl

/-- With no enclosing label a `break l` is refused by the syntactic rule. -/
theorem break_without_label_rejected {result : Option (Ty .value)} {scope : Scope}
    (label : Identifier) :
    BStmt.breakLabelsOk (result := result) [] (BStmt.core (BCore.break (scope := scope) label)) =
      false := by
  simp only [BStmt.breakLabelsOk, BCore.breakLabelsOk, List.any_nil]

/-- An unlabelled `forever` admits no break at the top level: there is no label, so the only
    written exit of its body is `return`. -/
theorem forever_none_no_break {result : Option (Ty .value)} {scope : Scope}
    (body : BBraced result scope) (label : Identifier) :
    BCore.breakLabelsOk [] (.forever none body) = BBraced.breakLabelsOk [] body ∧
    BStmt.breakLabelsOk (result := result) [] (BStmt.core (BCore.break (scope := scope) label)) =
      false :=
  ⟨forever_none_label_unchanged body, break_without_label_rejected label⟩

/-- The root walk agrees with the syntactic break-scoped predicate. -/
theorem breakScoped_of_root {result : Option (Ty .value)} {scope : Scope}
    (body : BBraced result scope) (root : BBraced.breakLabelsOk [] body = true) :
    breakScoped body := root

/-! Direct-call resolution. The parameter fit is computed from declared argument types, independent
    of the runtime environment: `bindArgsFor` reverses both the parameters and the argument value
    list, so matching them in reversed order is equivalent to matching them in written order, and
    the value part of every slot is irrelevant to the type comparison. -/

/-- Pointwise equality of two type lists. -/
def fitTypes : List (Ty .value) → List (Ty .value) → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a = b) && fitTypes as bs
  | _, _ => false

/-- Whether the declared argument types fit the declared parameters of a direct call. -/
def callArgsFit {scope : Scope} (args : List (TypedExpr scope)) (parameters : List Binding) : Bool :=
  fitTypes (parameters.reverse.map (fun p => p.type)) ((args.map (fun a => a.1)).reverse)

/-- Whether a direct call names a function of the table whose parameters fit its arguments. -/
def directCallResolves (functions : List BFunction) {scope : Scope} (call : DirectCall scope) : Bool :=
  match findFunction functions call.name with
  | none => false
  | some fn => callArgsFit call.args fn.parameters

mutual

/-- Whether every direct call of a statement resolves in the function table. -/
def BStmt.callsResolved (functions : List BFunction) {result : Option (Ty .value)}
    {before after : Scope} (stmt : BStmt result before after) : Bool :=
  match stmt with
  | .empty => true
  | .seq first second => BStmt.callsResolved functions first &&
      BStmt.callsResolved functions second
  | .core form => BCore.callsResolved functions form
  | .memory _ | .concurrency _ | .external _ | .security _ => true

/-- Whether every direct call of a block resolves in the function table. -/
def BBlock.callsResolved (functions : List BFunction) {result : Option (Ty .value)}
    {before after : Scope} (block : BBlock result before after) : Bool :=
  match block with
  | .done => true
  | .step first rest => BStmt.callsResolved functions first &&
      BBlock.callsResolved functions rest

/-- Whether every direct call of a braced body resolves in the function table. -/
def BBraced.callsResolved (functions : List BFunction) {result : Option (Ty .value)} {before : Scope}
    (body : BBraced result before) : Bool :=
  match body with
  | .braces block => BBlock.callsResolved functions block

/-- Whether every direct call of the variant arms resolves in the function table. -/
def BVariantArms.callsResolved (functions : List BFunction) {result : Option (Ty .value)}
    {scope : Scope} {allow : Bool} {names : List Identifier}
    {payloads : List (Option (Ty .value))}
    (arms : BVariantArms result scope allow names payloads) : Bool :=
  match arms with
  | .done => true
  | .nullary _ _ body rest => BBraced.callsResolved functions body &&
      BVariantArms.callsResolved functions rest
  | .payload _ _ _ body rest => BBraced.callsResolved functions body &&
      BVariantArms.callsResolved functions rest
  | .wildcard body _ _ => BBraced.callsResolved functions body

/-- Whether every direct call of a core form resolves in the function table. -/
def BCore.callsResolved (functions : List BFunction) {result : Option (Ty .value)}
    {before after : Scope} (form : BCore result before after) : Bool :=
  match form with
  | .callDirect call => directCallResolves functions call
  | .bindCall _ _ _ _ call => directCallResolves functions call
  | .ite _ yes no => BBraced.callsResolved functions yes &&
      BBraced.callsResolved functions no
  | .variantMatch _ arms => BVariantArms.callsResolved functions arms
  | .optionMatch _ _ _ someBranch noneBranch =>
      BBraced.callsResolved functions someBranch && BBraced.callsResolved functions noneBranch
  | .whileMeasure _ _ body => BBraced.callsResolved functions body
  | .forRange _ _ _ _ _ _ body => BBraced.callsResolved functions body
  | .forever _ body => BBraced.callsResolved functions body
  | _ => true

end

/-- Pointwise fit over actual slots entails a successful parameter bind. -/
theorem bindParams_some_of_fit (parameters : List Binding) (slots : List Slot)
    (fit : fitTypes (parameters.map (fun p => p.type)) (slots.map Sigma.fst) = true) :
    (bindParams slots parameters).isSome = true := by
  induction parameters generalizing slots with
  | nil =>
      cases slots with
      | nil =>
          simp only [List.map_nil, fitTypes, bindParams, Option.isSome]
      | cons _ _ =>
          simp only [List.map_nil, List.map_cons, fitTypes] at fit
          cases fit
  | cons parameter rest ih =>
      cases slots with
      | nil =>
          simp only [List.map_nil, List.map_cons, fitTypes] at fit
          cases fit
      | cons slot slots =>
          simp only [List.map_cons, fitTypes, Bool.and_eq_true] at fit
          obtain ⟨headFit, tailFit⟩ := fit
          have typeEq : parameter.type = slot.1 := by
            by_contra different
            have falseFit : decide (parameter.type = slot.1) = false :=
              decide_eq_false_iff_not.mpr different
            rw [falseFit] at headFit
            cases headFit
          cases bound : bindParams slots rest with
          | none =>
              have tailBound := ih slots tailFit
              simp only [bound, Option.isSome] at tailBound
              cases tailBound
          | some inner =>
              rw [bindParams]
              simp only [bound, typeEq, ↓reduceDIte]
              rfl

/-- The types of the argument slots of `bindArgsFor`, in bind order. -/
theorem argumentSlotTypes {scope : Scope} (env : Umgebung scope) (args : List (TypedExpr scope)) :
    ((args.map (fun a => (⟨a.1, a.2.wert env⟩ : Slot))).reverse).map Sigma.fst =
      (args.map (fun a => a.1)).reverse := by
  rw [List.map_reverse]
  simp only [List.map_map, Function.comp_apply]
  rfl

/-- A resolved call has fitting arguments, hence a successful bind into the callee environment. -/
theorem bindArgsFor_some_of_fit {scope : Scope} (env : Umgebung scope) (args : List (TypedExpr scope))
    (parameters : List Binding) (fit : callArgsFit args parameters = true) :
    (bindArgsFor env args parameters).isSome = true := by
  unfold bindArgsFor
  apply bindParams_some_of_fit
  rw [argumentSlotTypes]
  exact fit

/-- A resolved direct call finds a function and fits its parameters. -/
theorem directCallResolves_some (functions : List BFunction) {scope : Scope} (call : DirectCall scope)
    (resolved : directCallResolves functions call = true) :
    ∃ fn : BFunction, findFunction functions call.name = some fn ∧
      callArgsFit call.args fn.parameters = true := by
  unfold directCallResolves at resolved
  cases found : findFunction functions call.name with
  | none =>
      simp only [found] at resolved
      cases resolved
  | some fn =>
      exact ⟨fn, rfl, by simpa only [found] using resolved⟩

/-- Entering a resolved callee yields a running configuration, never a held error. -/
theorem enterDirect_resolved_running {result : Option (Ty .value)} {scope : Scope}
    (fn : BFunction) (args : List (TypedExpr scope)) (callerEnv : Umgebung scope)
    (returnFrame : BFrame scope fn.parameters.reverse) (calleeRest : BCont scope)
    (functions : List BFunction) (fit : callArgsFit args fn.parameters = true) :
    ∃ next, enterDirect (result := result) fn args callerEnv returnFrame calleeRest functions =
      some next ∧ next.status = .running := by
  unfold enterDirect
  cases bound : bindArgsFor callerEnv args fn.parameters with
  | none =>
      have isSome := bindArgsFor_some_of_fit callerEnv args fn.parameters fit
      simp only [bound, Option.isSome] at isSome
      cases isSome
  | some calleeEnv =>
      cases fn.body with
      | braces block =>
          refine ⟨_, rfl, rfl⟩

end Gabbro.Core.Base.Impl
