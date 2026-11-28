module

public import Core.Ast.Declaration.FutureOwnershipPaths
public import Core.Ast.Semantik.Runtime.Frame

@[expose] public section

namespace Gabbro.Core.Ast

open Semantik FutureOwnership

/-- Synchronous and asynchronous declarations share a unit's call namespace. The
    result is the value obtained on return from a synchronous call or on readiness
    of an asynchronous call. -/
structure CallSignature where
  name : Identifier
  parameters : List (Ty .value)
  result : Option (Ty .value)
  asynchronous : Bool

/-- The future slot is the identity supplied by lexical resolution of the
    binding, stable across nested scopes that use it. -/
inductive CallDestination where
  | discard
  | value (type : Ty .value)
  | future (slot : Nat)

def CallSignature.resolve (signatures : List CallSignature) (name : Identifier) :
    Option CallSignature :=
  match signatures.filter (fun signature => signature.name.val == name.val) with
  | [signature] => some signature
  | [] | _ :: _ :: _ => none

def CallSignature.accepts (signature : CallSignature) : CallDestination → Bool
  | .discard => !signature.asynchronous
  | .value type =>
    !signature.asynchronous && (signature.result.map (tyFits · type)).getD false
  | .future _ => signature.asynchronous

/-- Use the direct-call runtime's argument compatibility test, including its
    arity check and interval containment. -/
def CallSignature.argumentsFit (signature : CallSignature) (call : DirectCall scope) : Bool :=
  let sources := call.args.map Sigma.fst
  sources.length == signature.parameters.length &&
    (sources.zip signature.parameters).all (fun pair => tyFits pair.1 pair.2)

/-- Proof-carrying resolution for lowering a call and projecting its ownership
    event. Each call records the signature from the same lookup used to type it. -/
structure TypedCall (signatures : List CallSignature) (call : DirectCall scope)
    (destination : CallDestination) where
  signature : CallSignature
  resolved : CallSignature.resolve signatures call.name = some signature
  arguments : signature.argumentsFit call = true
  compatible : signature.accepts destination = true

def TypedCall.resolve (signatures : List CallSignature) (call : DirectCall scope)
    (destination : CallDestination) : Option (TypedCall signatures call destination) :=
  match found : CallSignature.resolve signatures call.name with
  | none => none
  | some signature =>
    if arguments : signature.argumentsFit call = true then
      if compatible : signature.accepts destination = true then
        some ⟨signature, found, arguments, compatible⟩
      else none
    else none

def TypedCall.futureFlow (_call : TypedCall signatures call destination) : Flow :=
  match destination with
  | .discard | .value _ => .skip
  | .future slot => .event (.create slot)

/-- An async call can only introduce a future. On every complete path starting
    with that call and admitted by the ownership checker, the first disposition
    of the binding consumes the created future, before any reuse of its slot. -/
def TypedAsyncCallOwnershipAussage : Prop :=
  ∀ (scope : Scope) (signatures : List CallSignature) (call : DirectCall scope)
    (destination : CallDestination) (typed : TypedCall signatures call destination),
    typed.signature.asynchronous = true →
      ∃ slot, destination = .future slot ∧
        ∀ rest, let flow := Flow.seq typed.futureFlow rest
          flow.check = true → ∀ events continues, Path flow events continues →
            ∃ disposition later, eventsAt slot events = none :: some disposition :: later ∧
              Paired later

theorem typedAsyncCallOwnership : TypedAsyncCallOwnershipAussage := by
  intro scope signatures call destination typed asyncTarget
  have compatible := typed.compatible
  cases destination with
  | discard =>
    simp only [CallSignature.accepts, asyncTarget, Bool.not_true, Bool.false_eq_true] at compatible
  | value type =>
    simp only [CallSignature.accepts, asyncTarget, Bool.not_true, Bool.false_and,
      Bool.false_eq_true] at compatible
  | future slot =>
    refine ⟨slot, rfl, ?_⟩
    intro rest
    dsimp only
    intro checked events continues path
    have paired := (futureOwnershipSound _ checked events continues path).2 slot
    change Path (.seq (.event (.create slot)) rest) events continues at path
    have starts : ∃ tail, events = .create slot :: tail := by
      cases path with
      | seqStopped first => cases first
      | seqNext first continued =>
        cases first
        exact ⟨_, rfl⟩
    obtain ⟨tail, rfl⟩ := starts
    simp only [eventsAt, if_pos rfl] at paired ⊢
    generalize eventsAt slot tail = observed at paired ⊢
    cases paired with
    | pair remaining => exact ⟨_, _, rfl, remaining⟩

/-- The same typed non-void invocation is rejected when its future is ignored.
    With an explicit binding, an ownership-checked path can await its future. -/
def TypedAsyncCallOwnershipErfuellbarAussage : Prop :=
  ∃ (call : DirectCall []) (signature : CallSignature) (slot : Nat)
    (typed : TypedCall [signature] call (.future slot)),
    signature.asynchronous = true ∧ signature.result.isSome = true ∧ call.args ≠ [] ∧
    TypedCall.resolve [signature] call .discard = none ∧
    TypedCall.resolve [signature] call (.future slot) = some typed ∧
    let flow := Flow.seq typed.futureFlow (.event (.consume slot .awaited))
    flow.check = true ∧ Path flow [.create slot, .consume slot .awaited] true

theorem typedAsyncCallOwnership_erfuellbar : TypedAsyncCallOwnershipErfuellbarAussage := by
  let name : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let call : DirectCall [] := ⟨name, directName_of_singleton rfl, [⟨.bool, .trueLit⟩]⟩
  let signature : CallSignature := ⟨name, [.bool], some .bool, true⟩
  let typed : TypedCall [signature] call (.future 0) := ⟨signature, rfl, rfl, rfl⟩
  let create : Flow := typed.futureFlow
  let consume : Flow := .event (.consume 0 .awaited)
  have created : Balanced create ∅ (.next {0}) := .event (.create (Finset.notMem_empty _))
  have empty : ({0} : Live).erase 0 = ∅ := by
    ext slot
    simp only [Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    exact fun h => h.1 h.2
  have consumed : Balanced consume {0} (.next ∅) := by
    rw [← empty]
    exact .event (.consume (Finset.mem_singleton_self _))
  exact ⟨call, signature, 0, typed, rfl, rfl, (by intro eq; cases eq), rfl, rfl,
    (futureOwnershipComplete (.seq create consume)).mpr ⟨_, .seqNext created consumed, rfl⟩,
    .seqNext .event .event⟩

end Gabbro.Core.Ast
