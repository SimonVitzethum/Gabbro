/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SpanCode.lean
  Subject:   The span table is generated over the real elaborated code: the
             code field of every span-carrying fragment equals the code of the
             corresponding elaborated fragment. The induction uses the mutual
             recursor of the statement family, so it mirrors the elaboration
             recursion on statements, blocks, braces and arms. No definition,
             model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SpanElaborierung
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.ZielAusserhalbSpannen
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem spanStmt_code {result before after} (tree : Stmt result before after) :
    (spanStmt tree).code = (stmt tree).code := by
  refine Stmt.rec
    (motive_1 := fun before after tree => (spanStmt tree).code = (stmt tree).code)
    (motive_2 := fun before after tree => (spanBlock tree).code = (block tree).code)
    (motive_3 := fun before tree => (spanBracedBlock tree).code = (bracedBlock tree).code)
    (motive_4 := fun scope allowed labels payloads arms =>
      (spanVariantArms arms).body.code = (variantArms arms).body.code ∧
      (spanVariantArms arms).branches = (variantArms arms).branches)
    ?letValue ?assignVar ?ret ?ite ?retVoid ?letMutable ?directCall ?bindDirect
    ?whileBounded ?forRange ?tupleBind ?assignField ?letMutableValue ?variantMatch
    ?letOption ?retOption ?letRegion ?forever ?access ?emit ?release ?narrowElse
    ?done ?step ?braced ?armsDone ?armsNullary ?armsPayload ?armsWildcard tree
  case letValue =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case assignVar =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case ret =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case ite =>
    intros
    rename_i condition yes no ihYes ihNo
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
    rw [ihYes, ihNo]
  case retVoid =>
    intros
    simp only [spanStmt, stmt, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  case letMutable =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case directCall =>
    intros
    simp only [spanStmt, stmt, spanCallCode_code, Fragment.mitScope_code]
  case bindDirect =>
    intros
    simp only [spanStmt, stmt, spanCallCode_code, Fragment.mitScope_code]
  case whileBounded =>
    intros
    rename_i condition bound staticBound nonnegative overflow body ih
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
    rw [ih]
  case forRange =>
    intros
    rename_i name ordinary lower upper static overflow body ih
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
    rw [ih]
  case tupleBind =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case assignField =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case letMutableValue =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case variantMatch =>
    intros
    rename_i value arms ih
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, CutFragment.ausdruck,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
    rw [ih.2, ih.1]
  case letOption =>
    intros
    simp only [spanStmt, stmt, spanOptionCode_code, CutFragment.code_anhaengen,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case retOption =>
    intros
    simp only [spanStmt, stmt, spanOptionCode_code, CutFragment.code_anhaengen,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
  case letRegion =>
    intros
    simp only [spanStmt, stmt, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  case forever =>
    intros
    rename_i label body ih
    simp only [spanStmt, stmt, CutFragment.code_anhaengen, Fragment.anhaengen,
      CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
    rw [ih]
  case access =>
    intros
    simp only [spanStmt, stmt, spanAccessCode_code, Fragment.mitScope_code]
  case emit =>
    intros
    simp only [spanStmt, stmt, CutFragment.einzel, Fragment.einzel, Fragment.mitScope_code]
  case release =>
    intros
    simp only [spanStmt, stmt, CutFragment.code_vonFragment, Fragment.mitScope_code]
  case narrowElse =>
    intros
    simp only [spanStmt, stmt, narrowCode, CutFragment.code_anhaengen, CutFragment.einzel,
      CutFragment.code_vonFragment, Fragment.anhaengen, Fragment.einzel,
      Fragment.leer, Fragment.mitScope_code, spanNarrowFailure_code]
  case done =>
    intros
    rfl
  case step =>
    intros
    rename_i first next ihFirst ihNext
    simp only [spanBlock, block, CutFragment.code_anhaengen, Fragment.anhaengen]
    rw [ihFirst, ihNext]
  case braced =>
    intros
    rename_i body ihBody
    simp only [spanBracedBlock, bracedBlock, CutFragment.code_anhaengen,
      CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
    rw [ihBody]
  case armsDone =>
    intros
    exact ⟨rfl, rfl⟩
  case armsNullary =>
    intros
    rename_i label caseName body tail bodyIH tailIH
    simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
      CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
      Fragment.einzel, Fragment.mitScope_code]
    constructor
    · rw [bodyIH, tailIH.1]
    · rw [tailIH.2, bodyIH]
  case armsPayload =>
    intros
    rename_i label binder ordinary body tail bodyIH tailIH
    simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
      CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
      Fragment.einzel, Fragment.mitScope_code]
    constructor
    · rw [bodyIH, tailIH.1]
    · rw [tailIH.2, bodyIH]
  case armsWildcard =>
    intros
    rename_i body nonempty shape bodyIH
    exact ⟨bodyIH, rfl⟩

theorem spanBlock_code {result before after} (tree : Block result before after) :
    (spanBlock tree).code = (block tree).code := by
  let rec go {res : Option (Ty .value)} {b a : Scope} (t : Block res b a) :
      (spanBlock t).code = (block t).code :=
    match t with
    | .done => rfl
    | .step first rest => by
        simp only [spanBlock, block, CutFragment.code_anhaengen, Fragment.anhaengen]
        rw [spanStmt_code first, go rest]
  exact go tree

theorem spanBracedBlock_code {result before} (tree : BracedBlock result before) :
    (spanBracedBlock tree).code = (bracedBlock tree).code := by
  cases tree with
  | braces body =>
      simp only [spanBracedBlock, bracedBlock, CutFragment.code_anhaengen,
        CutFragment.einzel, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code]
      rw [spanBlock_code body]

theorem spanVariantArms_code {result scope allowed labels payloads}
    (arms : VariantArms result scope allowed labels payloads) :
    (spanVariantArms arms).body.code = (variantArms arms).body.code ∧
    (spanVariantArms arms).branches = (variantArms arms).branches := by
  let rec go {res : Option (Ty .value)} {s : Scope} {allow : Bool}
      {l : List Identifier} {p : List (Option (Ty .value))}
      (a : VariantArms res s allow l p) :
      (spanVariantArms a).body.code = (variantArms a).body.code ∧
      (spanVariantArms a).branches = (variantArms a).branches :=
    match a with
    | .done => ⟨rfl, rfl⟩
    | .nullary _ _ body rest => by
        have restIH := go rest
        have bodyIH := spanBracedBlock_code body
        simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
          CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
          Fragment.einzel, Fragment.mitScope_code]
        constructor
        · rw [bodyIH, restIH.1]
        · rw [restIH.2, bodyIH]
    | .payload _ _ _ body rest => by
        have restIH := go rest
        have bodyIH := spanBracedBlock_code body
        simp only [spanVariantArms, variantArms, CutMatchCode.prepend, MatchCode.prepend,
          CutFragment.code_anhaengen, CutFragment.einzel, Fragment.anhaengen,
          Fragment.einzel, Fragment.mitScope_code]
        constructor
        · rw [bodyIH, restIH.1]
        · rw [restIH.2, bodyIH]
    | .wildcard body _ _ => ⟨spanBracedBlock_code body, rfl⟩
  exact go arms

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
        Fragment.anhaengen, Fragment.einzel, Fragment.leer, Fragment.mitScope_code,
        List.append_nil, List.append_assoc]
      rw [spanFunctionCode_code]

theorem spanUnitBody_code {before after} (tree : UnitBody before after) :
    (spanUnitBody tree).code = (unitBody tree).code := by
  induction tree with
  | done => rfl
  | step first rest ihRest =>
      simp only [spanUnitBody, unitBody, CutFragment.code_anhaengen, Fragment.anhaengen]
      rw [spanDecl_code first, ihRest]

theorem spanProgramm_code (u : Ast.Unit) :
    (spanProgramm u).code = (programm u).code := by
  simp only [spanProgramm, programm, CutFragment.code_anhaengen, CutFragment.einzel,
    Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code, List.append_assoc]
  rw [spanUnitBody_code u.2]

/-- The inner-case jump bound stated over the real elaborated program code: a
    jump emitted inside a span of the program's code stays inside that span. -/
theorem exprSpans_zielBleibtInSpanne_programm (u : Ast.Unit) :
    ∀ pair ∈ exprSpans u, ∀ (i : Nat) (cmd : Befehl) (t : Nat),
      (programm u).code[i]? = some cmd →
      t ∈ schnittSprungZiele cmd i →
      pair.1 ≤ i ∧ i < pair.2 →
      pair.1 ≤ t ∧ t ≤ pair.2 := by
  intro pair hp i cmd t lookup ht hinside
  apply exprSpans_zielBleibtInSpanne u pair hp i cmd t
  · simpa only [spanProgramm_code] using lookup
  · exact ht
  · exact hinside

end Gabbro.Core.Ast.InternalState
