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

theorem asyncPrologueRufeSauber (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    RufeSauber (asyncPollPrologue name params slot) := by
  rw [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.ofParameters,
    AsyncFrameLayout.resume, AsyncFrameLayout.clearDispatch]
  apply RufeSauber.vonListe
  intro b mem n a bi h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h

theorem stmtRufeSauber {result before after} (tree : Stmt result before after)
    (clean : ScopeSourceTy before) : RufeSauber (stmt tree).code := by
  refine @Stmt.rec result
    (fun b a t => ScopeSourceTy b → RufeSauber (stmt t).code)
    (fun b a t => ScopeSourceTy b → RufeSauber (block t).code)
    (fun b t => ScopeSourceTy b → RufeSauber (bracedBlock t).code)
    (fun s al ls ps t => ScopeSourceTy s → OptionPayloadsSourceTy ps →
      RufeSauber (variantArms t).body.code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    before after tree clean
  case letValue =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case assignVar =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case ret =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case ite =>
    intro clean
    rename_i condition yes no ihYes ihNo
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    repeat' rw [RufeSauber.append_iff]
    exact ⟨⟨⟨⟨ausdruckRufeSauber 0 condition,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, ihYes clean⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, ihNo clean⟩
  case retVoid =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
    exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  case letMutable =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case directCall =>
    intro clean
    rename_i call
    simpa only [stmt, Fragment.mitScope_code] using callCodeRufeSauber call none clean
  case bindDirect =>
    intro clean
    rename_i name ordinary written valid call
    simpa only [stmt, Fragment.mitScope_code] using
      callCodeRufeSauber call (some written.type) clean
  case whileBounded =>
    intro clean
    rename_i condition bound static nonnegative overflow body ih
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    repeat' rw [RufeSauber.append_iff]
    exact ⟨⟨⟨⟨⟨ausdruckRufeSauber 0 bound,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
      ausdruckRufeSauber 0 condition⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, ih clean⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case forRange =>
    intro clean
    rename_i name ordinary lo hi static overflow body ih
    have bodyClean : ScopeSourceTy (rangeBinding name low high :: before) := by
      intro b mem
      simp only [List.mem_cons] at mem
      rcases mem with equal | mem
      · subst b
        simp only [rangeBinding, rangeType, SourceTy]
      · exact clean b mem
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    repeat' rw [RufeSauber.append_iff]
    exact ⟨⟨⟨⟨⟨⟨ausdruckRufeSauber 0 lo, ausdruckRufeSauber 1 hi⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, ih bodyClean⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case tupleBind =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case assignField =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case letMutableValue =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ausdruckRufeSauber 0 _, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case variantMatch =>
    intro clean
    rename_i value arms ih
    have sourceValue : SourceTy (variantValueType name labels payloads) := exprSourceTy clean value
    have layoutClean : SourceTy (variantLayout payloads) := by
      simpa only [variantValueType, SourceTy] using sourceValue.2
    have payloadsClean : OptionPayloadsSourceTy payloads := variantLayoutSourceTy layoutClean
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    repeat' rw [RufeSauber.append_iff]
    exact ⟨⟨ausdruckRufeSauber 0 value,
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, ih clean payloadsClean⟩
  case letOption =>
    intro clean
    rename_i mutable name ordinary carrier resolved value
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨rufeSauber_of_ausQuelleLeer (option_keinRufe 0 value []),
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case retOption =>
    intro clean
    rename_i declared value
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨rufeSauber_of_ausQuelleLeer (option_keinRufe 0 value []),
      rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case letRegion =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
    exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  case forever =>
    intro clean
    rename_i label body ih
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ih clean, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case access =>
    intro clean
    rename_i form
    simpa only [stmt, Fragment.mitScope_code] using
      rufeSauber_of_ausQuelleLeer (access_keinRufe form [])
  case emit =>
    intro clean
    simp only [stmt, Fragment.mitScope_code, Fragment.einzel]
    exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  case release =>
    intro clean
    simp only [stmt, releaseFragment, Fragment.mitScope_code, Fragment.einzel]
    exact rufeSauberSingleton _ (by intro n a bi h; cases h)
  case narrowElse =>
    intro clean
    rename_i source visible publicSource lower upper ordered failure
    simpa only [stmt, Fragment.mitScope_code] using
      rufeSauber_of_ausQuelleLeer (narrow_keinRufe source lower upper failure [])
  case done =>
    intro clean
    rfl
  case step =>
    intro clean
    rename_i first rest ihFirst ihRest
    simp only [block, Fragment.anhaengen]
    rw [RufeSauber.append_iff]
    exact ⟨ihFirst clean, ihRest (stmtSourceScope clean first)⟩
  case braced =>
    intro clean
    rename_i body ihBody
    simp only [bracedBlock, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    rw [RufeSauber.append_iff]
    exact ⟨ihBody clean, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  case armsDone =>
    intro clean payloadsClean
    simp only [variantArms, Fragment.leer]
    exact RufeSauber.nil
  case armsNullary =>
    intro clean payloadsClean
    rename_i label caseName body tail bodyIH tailIH
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code]
    repeat' rw [RufeSauber.append_iff]
    exact ⟨⟨bodyIH clean, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
      tailIH clean payloadsClean⟩
  case armsPayload =>
    intro clean payloadsClean
    rename_i label binder ordinary body tail bodyIH tailIH
    have bodyClean : ScopeSourceTy (payloadBinding binder type :: scope) :=
      consSourceScope payloadsClean.1 clean
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code]
    repeat' rw [RufeSauber.append_iff]
    exact ⟨⟨bodyIH bodyClean, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
      tailIH clean payloadsClean.2⟩
  case armsWildcard =>
    intro clean payloadsClean
    rename_i body nonempty shape bodyIH
    simpa only [variantArms] using bodyIH clean

theorem blockRufeSauber {result before after} (tree : Block result before after)
    (clean : ScopeSourceTy before) : RufeSauber (block tree).code := by
  induction tree with
  | done => exact RufeSauber.nil
  | step first rest ih =>
      simp only [block, Fragment.anhaengen]
      rw [RufeSauber.append_iff]
      exact ⟨stmtRufeSauber first clean, ih (stmtSourceScope clean first)⟩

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
      exact RufeSauber.nil
  | VariantArms.nullary label caseName body rest =>
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      repeat' rw [RufeSauber.append_iff]
      exact ⟨⟨bracedRufeSauber body clean,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, armsRufeSauber rest clean payloadsClean⟩
  | VariantArms.payload label binder ordinary body rest =>
      have bodyClean : ScopeSourceTy (payloadBinding binder type :: scope) :=
        consSourceScope payloadsClean.1 clean
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code]
      repeat' rw [RufeSauber.append_iff]
      exact ⟨⟨bracedRufeSauber body bodyClean,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩, armsRufeSauber rest clean payloadsClean.2⟩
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
      simp only [decl, Fragment.anhaengen, Fragment.einzel]
      rw [RufeSauber.append_iff]
      exact ⟨ausdruckRufeSauber 0 value, rufeSauberSingleton _ (by intro n a bi h; cases h)⟩
  | function name ordinary parameters result valid decreases body distinct returns effects =>
      simp only [decl, Fragment.anhaengen, Fragment.einzel]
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
      simp only [decl, asyncFunctionFragment, asyncPollBody, Fragment.mitScope_code,
        Fragment.anhaengen, Fragment.einzel, Fragment.leer, List.append_assoc]
      repeat' rw [RufeSauber.append_iff]
      exact ⟨⟨⟨⟨rufeSauberSingleton _ (by intro n a bi h; cases h),
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩,
        asyncPrologueRufeSauber args.1.name
          (args.1.parameters.map fun p => (Parameter.written p).type) 0⟩,
        functionCodeRufeSauber args.1.result none args.1.body
          (functionSourceScope clean args.1.parameters)⟩,
        rufeSauberSingleton _ (by intro n a bi h; cases h)⟩

theorem unitBodyRufeSauber {before after} (tree : UnitBody before after)
    (clean : ScopeSourceTy before) : RufeSauber (unitBody tree).code := by
  induction tree with
  | done => exact RufeSauber.nil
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
