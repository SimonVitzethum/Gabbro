/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/ProgramCallsClean.lean
  Subject:   Every direct call instruction in the code of an elaborated unit has
             source-shaped static argument types. The induction follows the mutual
             recursor of the statement family with the lexical scope threaded to
             each call site; no definition, model or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.ProgramCallsScope
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufeHerkunft
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem rufeSauberSingleton (b : Befehl)
    (none : ∀ name args bind, b ≠ Befehl.rufe name args bind) : RufeSauber [b] :=
  RufeSauber.einfach none

theorem optionCodeRufeSauber (slot : Nat) {scope : Scope} {count : Nat}
    (value : OptionInitializer scope count) : RufeSauber (optionCode slot value).code :=
  rufeSauber_of_ausQuelleLeer (option_keinRufe slot value [])

theorem accessCodeRufeSauber {before after} (form : Access before after) :
    RufeSauber (accessCode form).code :=
  rufeSauber_of_ausQuelleLeer (access_keinRufe form [])

theorem narrowCodeRufeSauber {result scope lo hi}
    (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) :
    RufeSauber (narrowCode source lower upper failure).code :=
  rufeSauber_of_ausQuelleLeer (narrow_keinRufe source lower upper failure [])

theorem optionPayloadsTail {payloads} (h : OptionPayloadsSourceTy (none :: payloads)) :
    OptionPayloadsSourceTy payloads := h

theorem optionPayloadsTailSome {ty payloads} (h : OptionPayloadsSourceTy (some ty :: payloads)) :
    OptionPayloadsSourceTy payloads := h.2

theorem optionPayloadsHead {ty payloads} (h : OptionPayloadsSourceTy (some ty :: payloads)) :
    SourceTy ty := h.1

theorem payloadBodyScope {scope binder type} (clean : ScopeSourceTy scope) (p : SourceTy type) :
    ScopeSourceTy (payloadBinding binder type :: scope) :=
  consSourceScope (by simpa only [payloadBinding] using p) clean

theorem rangeSourceScope {scope} (clean : ScopeSourceTy scope) (name : Identifier) (lo hi : Int) :
    ScopeSourceTy (rangeBinding name lo hi :: scope) := by
  intro b mem
  simp only [List.mem_cons] at mem
  rcases mem with equal | mem
  · subst b
    simp only [rangeBinding, rangeType, SourceTy]
  · exact clean b mem

theorem payloadsCleanOfValue {scope name labels payloads}
    (clean : ScopeSourceTy scope) (value : Expr scope (variantValueType name labels payloads)) :
    OptionPayloadsSourceTy payloads := by
  have sourceValue : SourceTy (variantValueType name labels payloads) := exprSourceTy clean value
  have joined : (∀ suffix, name ≠ ':' :: suffix) ∧ SourceTy (variantLayout payloads) := by
    simpa only [variantValueType, SourceTy] using sourceValue
  exact variantLayoutSourceTy joined.2

theorem asyncPrologueRufeSauber (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    RufeSauber (asyncPollPrologue name params slot) := by
  rw [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.ofParameters,
    AsyncFrameLayout.resume, AsyncFrameLayout.clearDispatch]
  apply RufeSauber.vonListe
  intro b mem n a bi h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h

theorem asyncVorbereitungRufeSauber (name : Identifier) (params : List (Ty .value)) :
    RufeSauber (Befehl.lesen 0 0 :: Befehl.blockEnde 1 :: asyncPollPrologue name params 0) := by
  rw [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.ofParameters,
    AsyncFrameLayout.resume, AsyncFrameLayout.clearDispatch]
  apply RufeSauber.vonListe
  intro b mem n a bi h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h

theorem asyncPollBodyRufeSauber (name : Identifier) (params : List (Ty .value))
    (body : Fragment) (bodyClean : RufeSauber body.code) :
    RufeSauber (asyncPollBody name params body).code := by
  simp only [asyncPollBody, Fragment.anhaengen, Fragment.leer]
  rw [RufeSauber.append_iff]
  exact ⟨asyncVorbereitungRufeSauber name params, bodyClean⟩

theorem asyncFunctionFragmentRufeSauber (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat) (effects : Option (List CarrierEffect))
    (body : Fragment) (bodyClean : RufeSauber body.code) :
    RufeSauber (asyncFunctionFragment name params result globals effects body).code := by
  simp only [asyncFunctionFragment, Fragment.anhaengen, Fragment.einzel]
  rw [RufeSauber.append_iff]
  exact ⟨rufeSauberSingleton _ (by intro n a bi h; cases h),
    asyncPollBodyRufeSauber name params body bodyClean⟩

theorem stmtRufeSauber {result before after} (tree : Stmt result before after)
    (clean : ScopeSourceTy before) : RufeSauber (stmt tree).code := by
  refine @Stmt.rec result
    (fun b a t => ScopeSourceTy b → RufeSauber (stmt t).code)
    (fun b a t => ScopeSourceTy b → RufeSauber (block t).code)
    (fun b t => ScopeSourceTy b → RufeSauber (bracedBlock t).code)
    (fun s al ls ps t => ScopeSourceTy s → OptionPayloadsSourceTy ps →
      RufeSauber (variantArms t).body.code)
    ?letValue ?assignVar ?ret ?ite ?retVoid ?letMutable ?directCall ?bindDirect
    ?whileBounded ?forRange ?tupleBind ?assignField ?letMutableValue ?variantMatch
    ?letOption ?retOption ?letRegion ?forever ?access ?emit ?release ?narrowElse
    ?done ?step ?braced ?armsDone ?armsNullary ?armsPayload ?armsWildcard
    before after tree clean
  case armsNullary =>
    intros
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code]
    repeat' rw [RufeSauber.append_iff]
    repeat' constructor
    all_goals first
      | solve_by_elim [optionPayloadsTail, optionPayloadsTailSome]
      | apply RufeSauber.vonListe
        intro b mem n a bi h
        aesop (config := { maxRuleApplications := 200, maxNormIterations := 100 })
  case armsPayload =>
    intros
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code]
    repeat' rw [RufeSauber.append_iff]
    repeat' constructor
    all_goals first
      | solve_by_elim [payloadBodyScope, optionPayloadsHead, consSourceScope,
          optionPayloadsTail, optionPayloadsTailSome]
      | apply RufeSauber.vonListe
        intro b mem n a bi h
        aesop (config := { maxRuleApplications := 200, maxNormIterations := 100 })
  all_goals
    intros
    try simp only [stmt, block, bracedBlock, releaseFragment, Fragment.mitScope_code,
      Fragment.anhaengen, Fragment.einzel, Fragment.leer, List.nil_append]
    repeat' rw [RufeSauber.append_iff]
    repeat' constructor
    all_goals
      first
      | exact ausdruckRufeSauber _ _
      | exact callCodeRufeSauber _ _ ‹ScopeSourceTy _›
      | exact optionCodeRufeSauber _ _
      | exact accessCodeRufeSauber _
      | exact narrowCodeRufeSauber _ _ _ _
      | exact RufeSauber.nil []
      | exact rufeSauberSingleton _ (by intro n a bi h; cases h)
      | solve_by_elim [rangeSourceScope, consSourceScope, payloadsCleanOfValue,
          stmtSourceScope, optionPayloadsTail, optionPayloadsTailSome]
      | apply RufeSauber.vonListe
        intro b mem n a bi h
        aesop (config := { maxRuleApplications := 200, maxNormIterations := 100 })

theorem blockRufeSauber {result before after} (tree : Block result before after)
    (clean : ScopeSourceTy before) : RufeSauber (block tree).code := by
  match tree with
  | Block.done => exact RufeSauber.nil []
  | Block.step first rest =>
      simp only [block, Fragment.anhaengen]
      rw [RufeSauber.append_iff]
      exact ⟨stmtRufeSauber first clean, blockRufeSauber rest (stmtSourceScope clean first)⟩
termination_by sizeOf tree

theorem bracedRufeSauber {result before} (tree : BracedBlock result before)
    (clean : ScopeSourceTy before) : RufeSauber (bracedBlock tree).code := by
  cases tree with
  | braces body =>
      simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      rw [RufeSauber.append_iff]
      exact ⟨blockRufeSauber body clean, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩

theorem armsRufeSauber {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads)
    (clean : ScopeSourceTy scope) (payloadsClean : OptionPayloadsSourceTy payloads) :
    RufeSauber (variantArms tree).body.code := by
  match tree with
  | VariantArms.done =>
      simp only [variantArms, Fragment.leer]
      exact RufeSauber.nil []
  | VariantArms.nullary label caseName body rest =>
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      repeat' rw [RufeSauber.append_iff]
      exact ⟨⟨bracedRufeSauber body clean,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, armsRufeSauber rest clean payloadsClean⟩
  | VariantArms.payload label binder ordinary body rest =>
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      repeat' rw [RufeSauber.append_iff]
      repeat' constructor
      all_goals first
        | exact bracedRufeSauber body (by
            intro b mem
            simp only [List.mem_cons] at mem
            rcases mem with equal | mem
            · subst b
              simpa only [payloadBinding] using payloadsClean.1
            · exact clean b mem)
        | exact rufeSauberSingleton _ (by intro n a bi h; cases h)
        | exact armsRufeSauber rest clean payloadsClean.2
  | VariantArms.wildcard body nonempty shape =>
      simpa only [variantArms] using bracedRufeSauber body clean
termination_by sizeOf tree

theorem functionCodeRufeSauber {scope} (result : Option WrittenType)
    (measure : Option (Measure scope)) (body : BracedBlock (writtenResult result) scope)
    (clean : ScopeSourceTy scope) : RufeSauber (functionCode result measure body).code := by
  cases measure with
  | none =>
      simp only [functionCode, measurePrologue, Fragment.mitScope_code, Fragment.anhaengen,
        Fragment.einzel, Fragment.leer, List.nil_append]
      rw [RufeSauber.append_iff]
      exact ⟨bracedRufeSauber body clean,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  | some m =>
      simp only [functionCode, measurePrologue, Fragment.mitScope_code, Fragment.anhaengen,
        Fragment.einzel, Fragment.leer]
      repeat' rw [RufeSauber.append_iff]
      exact ⟨⟨⟨ausdruckRufeSauber 0 m.expression,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
        bracedRufeSauber body clean⟩,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩

theorem declRufeSauber {before after} (tree : Decl before after)
    (clean : ScopeSourceTy before) : RufeSauber (decl tree).code := by
  cases tree with
  | constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      rw [RufeSauber.append_iff]
      exact ⟨ausdruckRufeSauber 0 value, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  | function name ordinary parameters result valid decreases body distinct returns effects _ =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      rw [RufeSauber.append_iff]
      exact ⟨rufeSauberSingleton _ (by intro n a bi h; cases h),
        functionCodeRufeSauber result decreases body (functionSourceScope clean parameters)⟩
  | record exported name fields valid distinct =>
      simp only [decl, Fragment.einzel]
      exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  | tagged exported name first tail valid distinct =>
      simp only [decl, Fragment.einzel]
      exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  | table item =>
      simp only [decl, tableInstruction, Fragment.einzel]
      exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  | effectGroup item =>
      simp only [decl, Fragment.einzel]
      exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  | environment name abi row secret =>
      simp only [decl, Fragment.einzel]
      exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  | asyncFunction args =>
      simp only [decl, Fragment.mitScope_code]
      exact asyncFunctionFragmentRufeSauber args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) before.length (declaredEffects args.1.effects)
        (functionCode args.1.result none args.1.body)
        (functionCodeRufeSauber args.1.result none args.1.body
          (functionSourceScope clean args.1.parameters))

theorem unitBodyRufeSauber {before after} (tree : UnitBody before after)
    (clean : ScopeSourceTy before) : RufeSauber (unitBody tree).code := by
  induction tree with
  | done => exact RufeSauber.nil []
  | step first rest ih =>
      simp only [unitBody, Fragment.anhaengen]
      rw [RufeSauber.append_iff]
      exact ⟨declRufeSauber first clean, ih (declSourceScope clean first)⟩

/-- Every direct call in the code of a source unit has source-shaped static
    argument types, i.e. no generated private variant tag. -/
theorem programmRufeSauber (u : Ast.Unit) : RufeSauber (programm u).code := by
  simp only [programm, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
  repeat' rw [RufeSauber.append_iff]
  exact ⟨⟨unitBodyRufeSauber u.2 (by intro b mem; cases mem),
    rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
    rufeSauberSingleton _ (by intro n a bi h; cases h)⟩

end Gabbro.Core.Beobachtung
