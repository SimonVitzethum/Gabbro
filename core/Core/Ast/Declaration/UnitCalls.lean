module

public import Core.Ast.Declaration.CallTyping
public import Core.Ast.Grammar

@[expose] public section

namespace Gabbro.Core.Ast

/-- Function signatures can be collected without inspecting any body. Keep
    declaration order and retain duplicates so lookup can refuse ambiguity. -/
def UnitBody.callSignatures : UnitBody before after → List CallSignature
  | .done => []
  | .step (.function name _ parameters result _ _ _ _ _ _ _) rest =>
    ⟨name, parameters.map (fun p => p.written.type), writtenResult result, false⟩ ::
      rest.callSignatures
  | .step (.asyncFunction args) rest =>
    ⟨args.1.name, args.1.parameters.map (fun p => (Parameter.written p).type), writtenResult args.1.result, true⟩ ::
      rest.callSignatures
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
    rest.callSignatures

/-- A source call retains its lexical scope and its destination for resolution. -/
structure CallSite where
  scope : Scope
  call : DirectCall scope
  destination : CallDestination

mutual

def Stmt.callSites : Stmt result before after → List CallSite
  | .directCall call => [⟨before, call, .discard⟩]
  | .bindDirect _ _ written _ call => [⟨before, call, .value written.type⟩]
  | .ite _ yes no => yes.callSites ++ no.callSites
  | .variantMatch _ arms => arms.callSites
  | .whileBounded _ _ _ _ _ body | .forRange _ _ _ _ _ _ body | .forever _ body => body.callSites
  | .letValue .. | .assignVar .. | .letMutable .. | .ret .. | .retVoid .. | .retOption ..
  | .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption .. | .letRegion ..
  | .access .. | .emit .. | .release .. | .narrowElse .. => []

def Block.callSites : Block result before after → List CallSite
  | .done => []
  | .step first rest => first.callSites ++ rest.callSites

def BracedBlock.callSites : BracedBlock result before → List CallSite
  | .braces body => body.callSites

def VariantArms.callSites : VariantArms result scope allowed labels payloads → List CallSite
  | .done => []
  | .nullary _ _ body rest | .payload _ _ _ body rest => body.callSites ++ rest.callSites
  | .wildcard body _ _ => body.callSites

end

def UnitBody.callSites : UnitBody before after → List CallSite
  | .done => []
  | .step (.function _ _ _ _ _ _ body _ _ _ _) rest => body.callSites ++ rest.callSites
  | .step (.asyncFunction args) rest => args.1.body.callSites ++ rest.callSites
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
    rest.callSites

/-- The body call check uses the same complete signature table at every site,
    including sites before their declaration and within recursive cycles. -/
def UnitBody.checkCalls (unit : UnitBody before after) : Bool :=
  let signatures := unit.callSignatures
  unit.callSites.all fun site => (TypedCall.resolve signatures site.call site.destination).isSome

def UnitCallTypingAussage : Prop :=
  ∀ (before after : Scope) (unit : UnitBody before after),
    unit.checkCalls = true ↔ ∀ site ∈ unit.callSites,
      ∃ typed : TypedCall unit.callSignatures site.call site.destination,
        TypedCall.resolve unit.callSignatures site.call site.destination = some typed

theorem unitCallTyping : UnitCallTypingAussage := by
  intro before after unit
  simp only [UnitBody.checkCalls, List.all_eq_true]
  constructor
  · intro checked site member
    have accepted := checked site member
    cases h : TypedCall.resolve unit.callSignatures site.call site.destination with
    | none => rw [h] at accepted; cases accepted
    | some typed => exact ⟨typed, rfl⟩
  · rintro resolved site member
    obtain ⟨typed, found⟩ := resolved site member
    rw [found]
    rfl

/-- A parsed unit has typed calls when its attributed syntax passes the
    complete-unit call check. Syntax trees can also represent ill-typed calls. -/
def UnitCallParse (text : Text.RawText) (unit : Unit) : Prop :=
  Parse (category := .unit) text unit ∧ unit.2.checkCalls = true

def UnitCallRoundTripAussage : Prop :=
  (∀ unit : Unit, unit.2.checkCalls = true → UnitCallParse (print (category := .unit) unit) unit) ∧
  (∀ text unit, UnitCallParse text unit →
    Canonicalisation .unit text (print (category := .unit) unit) ∧
      UnitCallParse (print (category := .unit) unit) unit)

theorem unitCallRoundTrip : UnitCallRoundTripAussage := by
  refine ⟨fun unit checked => ⟨parse_print (category := .unit) unit, checked⟩, ?_⟩
  intro text unit parsed
  exact ⟨print_parse parsed.1, parse_print (category := .unit) unit, parsed.2⟩

theorem UnitCallParse.deterministic (left : UnitCallParse text a) (right : UnitCallParse text b) :
    a = b :=
  parse_deterministic left.1 right.1

/-- A call in the first body resolves to a declaration in the tail. The
    first body's prefix alone cannot supply this signature. -/
def UnitForwardCallErfuellbarAussage : Prop :=
  ∃ (caller target : Decl [] []) (site : CallSite),
    let earlier : Unit := ⟨[], .step caller .done⟩
    let full : Unit := ⟨[], .step caller (.step target .done)⟩
    site ∈ earlier.2.callSites ∧
      CallSignature.resolve earlier.2.callSignatures site.call.name = none ∧
      earlier.2.checkCalls = false ∧ UnitCallParse (print (category := .unit) full) full

theorem unitForwardCall_erfuellbar : UnitForwardCallErfuellbarAussage := by
  let callerName : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let targetName : Identifier := keywordName 'g' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let ordinary := directName_of_singleton (name := callerName) rfl
  let call : DirectCall [] := ⟨targetName, directName_of_singleton rfl, [⟨.bool, .trueLit⟩]⟩
  let site : CallSite := ⟨[], call, .value .bool⟩
  have localName : callerName.val ≠ "mut".toList := by intro same; cases same
  let caller : Decl [] [] := .function callerName ordinary [] none
    (fun _ h => (List.not_mem_nil h).elim) none
    (.braces (.step (.bindDirect callerName ⟨localName, ordinary.1⟩ .bool trivial call) .done))
    List.nodup_nil (fun h => Bool.noConfusion h) none
  let parameter : Parameter [] := ⟨callerName, .bool, trivial, ordinary.1⟩
  let target : Decl [] [] := .function targetName (directName_of_singleton rfl) [parameter]
    (some .bool) (by intro t h; cases List.mem_singleton.mp h; trivial) none
    (.braces (.step (.ret rfl .trueLit trivial) .done))
    (List.nodup_singleton _) (fun _ => rfl) none
  exact ⟨caller, target, site, List.mem_cons_self, rfl, rfl, unitCallRoundTrip.1 _ rfl⟩

end Gabbro.Core.Ast
