module

public import Core.Ast.Declaration.Grammar.Readers
public import Core.Ast.Declaration.Vertrag.Klauseln
public import Core.Ast.Declaration.Vertrag.Druck
import Core.Ast.Declaration.Members
import Core.Ast.Declaration.Grammar.EffectReaders

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

theorem Surface.FunctionArgs.printReads (args : Surface.FunctionArgs before) (rest : List Token) :
    DeclReads before (args.declaration.printPieces.map PrintedToken.value ++ rest)
      ⟨before, args.declaration⟩ rest := by
  rcases args with ⟨name, ordinary, parameters, result, valid, measure, body, distinct, returns, effects,
    vertrag⟩
  have hpName : name.print.value = .word name.val := rfl
  have hpOpen : printOpen.value = openParen := rfl
  have hpArrow : printArrow.value = arrow := rfl
  have hpFn : printFn.value = keyword "fn" := rfl
  have hpDecreases : printDecreases.value = keyword "decreases" := rfl
  have bodyVertragHead : ∃ tail, (body.printPieces.map PrintedToken.value ++ rest) = openBrace :: tail := by
    cases body
    exact ⟨_, rfl⟩
  let afterVertrag := body.printPieces.map PrintedToken.value ++ rest
  let afterMeasure := (vertragPieces vertrag).map PrintedToken.value ++ afterVertrag
  let afterEffects := (measurePieces measure).map PrintedToken.value ++ afterMeasure
  let afterResult := (effectClausePieces effects).map PrintedToken.value ++ afterEffects
  let afterParams := (resultPieces result).map PrintedToken.value ++ afterResult
  have vertragHead : ∃ head tail, afterMeasure = head :: tail ∧
      (head = keyword "needs" ∨ head = keyword "gives" ∨ head = keyword "keeps" ∨
        head = keyword "induc" ∨ head = openBrace) := by
    obtain ⟨head, tail, eq, hor⟩ := vertragHead vertrag afterVertrag bodyVertragHead
    exact ⟨_, _, eq, hor⟩
  have measureHead : ∃ head tail, afterEffects = head :: tail ∧
      (head = openBrace ∨ head = keyword "decreases" ∨ head = keyword "needs" ∨ head = keyword "gives" ∨
        head = keyword "keeps" ∨ head = keyword "induc") := by
    cases measure with
    | none =>
        obtain ⟨head, tail, eq, hor⟩ := vertragHead
        refine ⟨_, tail, eq, ?_⟩
        rcases hor with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl rfl
    | some m => exact ⟨_, _, rfl, Or.inr (Or.inl rfl)⟩
  have resultHead : ∃ head tail, afterResult = head :: tail ∧
      (head = openBrace ∨ head = keyword "decreases" ∨ head = keyword "effects" ∨ head = keyword "needs" ∨
        head = keyword "gives" ∨ head = keyword "keeps" ∨ head = keyword "induc") := by
    cases effects with
    | none =>
        obtain ⟨head, tail, eq, hor⟩ := measureHead
        refine ⟨_, tail, eq, ?_⟩
        rcases hor with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    | some clause => exact ⟨_, _, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  have resultClosed : ∀ head, head = arrow ∨ head = keyword "in" →
      ∀ tail, afterResult ≠ head :: tail := by
    intro head hdisj tail equal
    obtain ⟨h, t, prefixEq, hor⟩ := resultHead
    rw [prefixEq] at equal
    rcases hdisj with rfl | rfl <;>
      rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases equal
  have bodyRead := body.printReads rest
  have vertragRead := vertragReads.printReads vertrag afterVertrag bodyVertragHead
  have effectRead := EffectClauseReads.printReads effects (rest := afterEffects) (by
    intro tail same
    obtain ⟨_, _, head, hor⟩ := measureHead
    rw [head] at same
    have hhead := (List.cons.inj same).1
    rcases hor with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hhead (by intro h; cases h))
  have measureRead : MeasureReads (functionScope before parameters) afterEffects measure afterMeasure := by
    cases measure with
    | none =>
        apply MeasureReads.absent
        intro tail same
        obtain ⟨_, _, head, hor⟩ := vertragHead
        change afterMeasure = keyword "decreases" :: tail at same
        rw [head] at same
        have hhead := (List.cons.inj same).1
        rcases hor with rfl | rfl | rfl | rfl | rfl <;> exact absurd hhead (by intro h; cases h)
    | some m =>
        have blocked : ¬ Continues 0 afterMeasure := by
          obtain ⟨_, _, head, hor⟩ := vertragHead
          rw [head]
          rcases hor with rfl | rfl | rfl | rfl | rfl
          · have hw : keyword "needs" = .word "needs".toList := rfl
            rw [hw]
            exact noOperatorAtClauseWord
          · have hw : keyword "gives" = .word "gives".toList := rfl
            rw [hw]
            exact noOperatorAtClauseWord
          · have hw : keyword "keeps" = .word "keeps".toList := rfl
            rw [hw]
            exact noOperatorAtClauseWord
          · have hw : keyword "induc" = .word "induc".toList := rfl
            rw [hw]
            exact noOperatorAtClauseWord
          · exact noOperatorAtOpenBrace
        simpa only [afterEffects, measurePieces, Expr.printTokens, List.map_cons,
          List.cons_append, hpDecreases] using
          (MeasureReads.present m (m.expression.printReads (minimum := 0) blocked))
  have resultRead : ResultReads before afterParams result afterResult := by
    cases result with
    | none => exact .absent (resultClosed _ (Or.inl rfl))
    | some written =>
      have read := written.printReads (valid written List.mem_cons_self)
        (resultClosed _ (Or.inr rfl))
      simpa only [afterParams, resultPieces, List.map_cons, List.cons_append, hpArrow] using
        (ResultReads.typed read)
  have paramsRead := ParamsRead.printReads (rest := afterParams) parameters
  simpa only [Surface.FunctionArgs.declaration, Decl.printPieces, functionPieces, vertragPieces,
    needsPieces, givesPieces, keepsPieces, keepsPrint, inducPieces, Expr.printTokens, List.map_append,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, hpFn, hpName, hpOpen,
    afterVertrag, afterMeasure, afterEffects, afterResult, afterParams] using
    (DeclReads.function name ordinary result valid parameters measure body distinct returns effects
      vertrag paramsRead resultRead effectRead measureRead vertragRead bodyRead)

theorem Decl.printReads (tree : Decl before after) (rest : List Token) :
    DeclReads before (tree.printPieces.map PrintedToken.value ++ rest) ⟨after, tree⟩ rest := by
  have hpConst : printConst.value = keyword "const" := rfl
  have hpName (name : Identifier) : name.print.value = .word name.val := rfl
  have hpColon : printColon.value = colon := rfl
  have hpAssign : printAssignment.value = assignment := rfl
  have hpSemi : printSemicolon.value = semicolon := rfl
  have hpOpenBrace : printOpenBrace.value = openBrace := rfl
  have hpCloseBrace : printCloseBrace.value = closeBrace := rfl
  cases tree with
  | constant name ordinary written valid value staticValue fits =>
    let rhs := value.printTokens ++ (semicolon :: rest)
    have writtenRead := written.printReads valid (rest := assignment :: rhs)
      (by intro tail impossible; cases impossible)
    have valueRead := value.printReads (minimum := 0) (rest := semicolon :: rest) noOperatorAtSemicolon
    simpa only [Decl.printPieces, Expr.printTokens, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc, hpConst, hpName, hpColon, hpAssign, hpSemi, rhs] using
      (DeclReads.constant name ordinary written valid value staticValue fits writtenRead valueRead)
  | function name ordinary parameters result valid measure body distinct returns effects vertrag =>
      exact Surface.FunctionArgs.printReads
        ⟨name, ordinary, parameters, result, valid, measure, body, distinct, returns, effects,
          vertrag⟩ rest
  | record exported name fields valid distinct =>
    have hpHead : (recordDeclarationHead exported).map PrintedToken.value = recordDeclarationPrefix exported := by
      cases exported <;> rfl
    have body := RecordMembersRead.printReads (rest := semicolon :: rest) fields valid
    simpa only [Decl.printPieces, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, hpHead, hpName, hpAssign, hpOpenBrace, hpCloseBrace, hpSemi] using
      (DeclReads.record exported name valid distinct body)
  | tagged exported name first tail valid distinct =>
    have hpHead : (taggedDeclarationHead exported).map PrintedToken.value = taggedDeclarationPrefix exported := by
      cases exported <;> rfl
    obtain ⟨_, firstRead, tailRead⟩ := variantMembers_printReads first tail (rest := semicolon :: rest) valid
    simpa only [Decl.printPieces, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, hpHead, hpName, hpAssign, hpOpenBrace, hpCloseBrace, hpSemi] using
      (DeclReads.tagged exported name valid distinct firstRead tailRead)
  | table item =>
    have body := TableFieldsRead.printReads (rest := closeBrace :: rest) item.fields item.valid
    simpa only [Decl.printPieces, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, hpCloseBrace] using (DeclReads.table item body)
  | effectGroup item =>
    have body := EffectListReads.printReads (read := CarrierEffectReads) (rest := semicolon :: rest)
      item.written WrittenCarrierEffect.printPieces (fun item _ suffix => CarrierEffectReads.printReads item suffix)
    simpa only [Decl.printPieces, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, hpCloseBrace, hpSemi] using (DeclReads.effectGroup item body)
  | environment name abi row secret =>
    simpa only [Decl.printPieces, LowLevel.printEnvironment_tokens] using
      (DeclReads.environment (before := before) (rest := rest) name abi row secret)

  | asyncFunction args =>
    exact DeclReads.asyncFunction args (args.1.printReads rest)

end Gabbro.Core.Ast
