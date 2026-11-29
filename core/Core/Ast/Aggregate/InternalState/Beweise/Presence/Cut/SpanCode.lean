/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SpanCode.lean
  Subject:   The span table is generated over the real elaborated code: the
             code field of every span-carrying fragment equals the code of the
             corresponding elaborated fragment. The mutual induction mirrors
             the elaboration recursion on statements, blocks, braces, arms,
             declarations and units. No definition, model or pinned statement
             changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanElaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

mutual

theorem spanStmt_code {result before after} (tree : Stmt result before after) :
    (spanStmt tree).code = (stmt tree).code := by
  cases tree with
  | letValue name ordinary value =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | assignVar ref visible writable value fits =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | ret declared value fits =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | ite condition yes no =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [spanBracedBlock_code yes, spanBracedBlock_code no]
  | retVoid declared =>
      simp only [spanStmt, stmt, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | letMutable name ordinary written valid value fits =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | directCall call =>
      simp only [spanStmt, stmt, spanCallCode_code, Fragment.mitScope_code]
  | bindDirect name ordinary written valid call =>
      simp only [spanStmt, stmt, spanCallCode_code, Fragment.mitScope_code]
  | whileBounded condition bound staticBound nonnegative overflow body =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [spanBracedBlock_code body]
  | forRange name ordinary lo hi staticBounds overflow body =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [spanBracedBlock_code body]
  | tupleBind pattern annotation checked value =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | assignField ref visible writable field index written value fits =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | letMutableValue name ordinary value =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | variantMatch name labels payloads value arms =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [(spanVariantArms_code arms).2, (spanVariantArms_code arms).1]
  | letOption mutable name ordinary carrier resolved value =>
      simp only [spanStmt, stmt, spanOptionCode_code, CutFragment.code_anhaengen,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | retOption declared value =>
      simp only [spanStmt, stmt, spanOptionCode_code, CutFragment.code_anhaengen,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | letRegion name ordinary region visible receiverOrdinary initializer =>
      simp only [spanStmt, stmt, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | forever label body =>
      simp only [spanStmt, stmt, CutFragment.code_anhaengen, Fragment.anhaengen,
        CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
      rw [spanBracedBlock_code body]
  | access form =>
      simp only [spanStmt, stmt, spanAccessCode_code, Fragment.mitScope_code]
  | emit channel value visible =>
      simp only [spanStmt, stmt, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | release channel value visible projection domain =>
      simp only [spanStmt, stmt, CutFragment.code_vonFragment, Fragment.mitScope_code]
  | narrowElse source visible publicSource lower upper ordered failure =>
      simp only [spanStmt, stmt, narrowCode, CutFragment.code_anhaengen,
        CutFragment.code_vonFragment, Fragment.anhaengen, Fragment.einzel,
        Fragment.leer, Fragment.mitScope_code, spanNarrowFailure_code]

theorem spanBlock_code {result before after} (tree : Block result before after) :
    (spanBlock tree).code = (block tree).code := by
  cases tree with
  | done => rfl
  | step first rest =>
      simp only [spanBlock, block, CutFragment.code_anhaengen, Fragment.anhaengen]
      rw [spanStmt_code first, spanBlock_code rest]

theorem spanBracedBlock_code {result before} (tree : BracedBlock result before) :
    (spanBracedBlock tree).code = (bracedBlock tree).code := by
  cases tree with
  | braces after body =>
      simp only [spanBracedBlock, bracedBlock, CutFragment.code_anhaengen,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [spanBlock_code body]

theorem spanVariantArms_code {result scope allowed labels payloads}
    (arms : VariantArms result scope allowed labels payloads) :
    (spanVariantArms arms).body.code = (variantArms arms).body.code ∧
    (spanVariantArms arms).branches = (variantArms arms).branches := by
  cases arms with
  | done => exact ⟨rfl, rfl⟩
  | nullary label caseName body rest =>
      obtain ⟨hrestBody, hrestBranches⟩ := spanVariantArms_code rest
      have hbody := spanBracedBlock_code body
      simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
        CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
        Fragment.einzel, Fragment.mitScope_code]
      constructor
      · rw [hrestBody, hbody]
      · rw [hrestBody, hrestBranches, hbody]
  | payload label binder ordinary body rest =>
      obtain ⟨hrestBody, hrestBranches⟩ := spanVariantArms_code rest
      have hbody := spanBracedBlock_code body
      simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
        CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
        Fragment.einzel, Fragment.mitScope_code]
      constructor
      · rw [hrestBody, hbody]
      · rw [hrestBody, hrestBranches, hbody]
  | wildcard body nonempty shape =>
      exact ⟨spanBracedBlock_code body, rfl⟩

end

theorem spanFunctionCode_code {result scope} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    (spanFunctionCode result measure body).code = (functionCode result measure body).code := by
  simp only [spanFunctionCode, functionCode, CutFragment.code_anhaengen,
    CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
    spanMeasurePrologue_code]
  rw [spanBracedBlock_code body]

theorem spanDecl_code {before after} (tree : Decl before after) :
    (spanDecl tree).code = (decl tree).code := by
  cases tree with
  | constant name ordinary written valid value fits exported =>
      simp only [spanDecl, decl, CutFragment.code_anhaengen, CutFragment.ausdruck,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  | function name ordinary parameters result visible measure body checked effects =>
      simp only [spanDecl, decl, CutFragment.code_anhaengen, CutFragment.einzel,
        Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [spanFunctionCode_code]
  | record ordinary name members valid exported =>
      simp only [spanDecl, decl, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | tagged ordinary name first tail valid exported =>
      simp only [spanDecl, decl, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | table item =>
      simp only [spanDecl, decl, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | effectGroup item =>
      simp only [spanDecl, decl, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  | environment name abi row visible =>
      simp only [spanDecl, decl, CutFragment.code_vonFragment, Fragment.mitScope_code]
  | asyncFunction a =>
      simp only [spanDecl, decl, asyncFunctionFragment, asyncPollBody,
        CutFragment.code_anhaengen, CutFragment.einzel, CutFragment.code_vonFragment,
        Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code]
      rw [spanFunctionCode_code]

theorem spanUnitBody_code {before after} (tree : UnitBody before after) :
    (spanUnitBody tree).code = (unitBody tree).code := by
  cases tree with
  | done => rfl
  | step first rest =>
      simp only [spanUnitBody, unitBody, CutFragment.code_anhaengen, Fragment.anhaengen]
      rw [spanDecl_code first, spanUnitBody_code rest]

theorem spanProgramm_code (u : Ast.Unit) :
    (spanProgramm u).code = (programm u).code := by
  simp only [spanProgramm, programm, CutFragment.code_anhaengen, CutFragment.einzel,
    Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code, List.append_assoc]
  rw [spanUnitBody_code u.2]

end Gabbro.Core.Ast.InternalState
