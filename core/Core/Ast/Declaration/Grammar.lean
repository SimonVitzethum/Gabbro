module

public import Core.Ast.Declaration.Readers
public import Core.Ast.Declaration.Vertrag.Klauseln
public import Core.Ast.Declaration.Vertrag.Druck
import Core.Ast.Declaration.Members
import Core.Ast.Declaration.EffectReaders

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

-- Mirror StmtReads.assign_inversion with the written type and const initializer.
theorem DeclReads.constant_inversion
    (read : DeclReads before (keyword "const" :: .word spelling :: colon :: input) tree rest) :
    ∃ (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid before)
      (type : Ty .value) (value : Expr before type) (staticValue : value.static) (fits : Fits type written.type) (rhs : List Token),
      name.val = spelling ∧ TypeReads before input written (assignment :: rhs) ∧
      ExprReads before 0 rhs value (semicolon :: rest) ∧
      tree = ⟨_, .constant name ordinary written valid value staticValue fits⟩ := by
  generalize same : (keyword "const" :: Token.word spelling :: colon :: input) = tokens at read
  cases read with
  | constant name ordinary written valid value staticValue fits typeRead exprRead =>
    have tail := List.cons.inj (List.cons.inj same).2
    have nameEq := Token.word.inj tail.1
    cases (List.cons.inj tail.2).2
    exact ⟨name, ordinary, written, valid, _, value, staticValue, fits, _, nameEq.symm, typeRead, exprRead, rfl⟩
  | function => cases same
  | record exported => cases exported <;> cases same
  | tagged exported => cases exported <;> cases same
  | table item =>
    cases item with
    | mk exported => cases exported <;> cases same
  | effectGroup item =>
    cases item with
    | mk exported => cases exported <;> cases same
  | environment => cases same
  | asyncFunction => cases same

private theorem DeclReads.async_inversion
    (read : DeclReads before (keyword "async" :: input) tree rest) :
    ∃ args : Surface.AsyncFunctionArgs before, DeclReads before input ⟨before, args.1.declaration⟩ rest ∧
      tree = ⟨before, .asyncFunction args⟩ := by
  generalize same : keyword "async" :: input = tokens at read
  cases read with
  | asyncFunction args wrapped =>
    cases (List.cons.inj same).2
    exact ⟨args, wrapped, rfl⟩
  | record exported => cases exported <;> cases (List.cons.inj same).1
  | tagged exported => cases exported <;> cases (List.cons.inj same).1
  | table item => cases item with | mk exported => cases exported <;> cases (List.cons.inj same).1
  | effectGroup item => cases item with | mk exported => cases exported <;> cases (List.cons.inj same).1
  | constant | function | environment => cases (List.cons.inj same).1

-- Mirror BlockReads.braced_inversion and keep every header derivation in token order.
theorem DeclReads.function_inversion
    (read : DeclReads before (keyword "fn" :: .word spelling :: openParen :: input) tree rest) :
    ∃ (name : Identifier) (ordinary : directName name) (ps : List (Parameter before))
      (result : Option WrittenType) (valid : ∀ t ∈ result.toList, WrittenType.valid before t)
      (measure : Option (Measure (functionScope before ps)))
      (body : BracedBlock (writtenResult result) (functionScope before ps))
      (distinct : (ps.map (fun p => p.name.val)).Nodup)
      (returns : result.isSome = true → body.returns = true)
      (effects : Option (EffectClause before ps))
      (vertrag : FnVertrag before ps)
      (afterParams afterResult afterEffects afterMeasure afterVertrag : List Token),
      name.val = spelling ∧ ParamsRead before input ps afterParams ∧
      ResultReads before afterParams result afterResult ∧
      EffectClauseReads before ps afterResult effects afterEffects ∧
      MeasureReads (functionScope before ps) afterEffects measure afterMeasure ∧
      vertragReads before ps afterMeasure vertrag afterVertrag ∧
      BlockReads (writtenResult result) (functionScope before ps) afterVertrag body rest ∧
      tree = ⟨before, .function name ordinary ps result valid measure body distinct returns effects
        vertrag⟩ := by
  generalize same : (keyword "fn" :: .word spelling :: openParen :: input) = tokens at read
  cases read with
  | function name ordinary result valid parameters measure body distinct returns effects vertrag
      paramsRead resultRead effectRead measureRead vertragRead blockRead =>
    simp only [List.cons.injEq, Token.word.injEq] at same
    obtain ⟨_, spellingEq, _, inputEq⟩ := same
    subst input
    exact ⟨name, ordinary, parameters, result, valid, measure, body, distinct, returns,
      effects, vertrag, _, _, _, _, _, spellingEq.symm, paramsRead, resultRead, effectRead,
      measureRead, vertragRead, blockRead, rfl⟩
  | constant => cases same
  | record exported => cases exported <;> cases same
  | tagged exported => cases exported <;> cases same
  | table item =>
    cases item with
    | mk exported => cases exported <;> cases same
  | effectGroup item =>
    cases item with
    | mk exported => cases exported <;> cases same
  | environment => cases same
  | asyncFunction => cases same

local macro "deny_declaration" equality:ident : tactic =>
  `(tactic|
    (exfalso
     first
     | (cases (List.cons.inj $equality).1; done)
     | cases (List.cons.inj (List.cons.inj $equality).2).1))

-- Mirror StmtReads.deterministic, using the header and body derivations in order.
theorem DeclReads.deterministic (left : DeclReads before input a rest)
    (right : DeclReads before input b rest') : a = b ∧ rest = rest' := by
  induction left generalizing b rest' with
  | constant name ordinary written valid value staticValue fits typeRead exprRead =>
      obtain ⟨name', ordinary', written', valid', type', value', staticValue', fits', rhs',
        nameEq, typeRead', exprRead', treeEq⟩ := DeclReads.constant_inversion right
      have nameFull : name' = name := Subtype.ext nameEq
      subst name'
      obtain ⟨wEq, tailEq⟩ := TypeReads.deterministic typeRead typeRead'
      cases wEq
      injection tailEq with rhsEq
      subst rhs'
      obtain ⟨vEq, restEq⟩ := ExprReads.deterministic exprRead exprRead'
      cases vEq
      injection restEq with hrest
      subst rest'
      exact ⟨treeEq.symm, rfl⟩
  | function name ordinary result valid parameters measure body distinct returns effects vertrag
      paramsRead resultRead effectRead measureRead vertragRead blockRead =>
      obtain ⟨name', ordinary', ps, result', valid', measure', body', distinct', returns', effects',
        vertrag', afterParams, afterResult, afterEffects, afterMeasure, afterVertrag, nameEq, paramsRead',
        resultRead', effectRead', measureRead', vertragRead', blockRead', treeEq⟩ :=
        DeclReads.function_inversion right
      have nameFull : name' = name := Subtype.ext nameEq
      subst name'
      obtain ⟨paramsEq, afterParamsEq⟩ := ParamsRead.deterministic paramsRead paramsRead'
      cases paramsEq
      subst afterParams
      obtain ⟨resultEq, afterResultEq⟩ := resultRead.deterministic resultRead'
      cases resultEq
      subst afterResult
      obtain ⟨effectsEq, afterEffectsEq⟩ := effectRead.deterministic effectRead'
      cases effectsEq
      subst afterEffects
      obtain ⟨measureEq, afterMeasureEq⟩ := measureRead.deterministic measureRead'
      cases measureEq
      subst afterMeasure
      obtain ⟨vertragEq, afterVertragEq⟩ := vertragRead.deterministic vertragRead'
      cases vertragEq
      subst afterVertrag
      obtain ⟨bodyEq, restEq⟩ := BlockReads.deterministic blockRead blockRead'
      cases bodyEq
      exact ⟨treeEq.symm, restEq⟩

  | record exported name valid distinct fieldsRead =>
    generalize same : (recordDeclarationPrefix exported ++ [Token.word name.val, assignment, openBrace] ++ _) =
      tokens at right
    cases right with
    | record otherExported otherName otherValid otherDistinct otherFields =>
      cases exported <;> cases otherExported
      · have tail := (List.cons.inj same).2
        have nameEq := Subtype.ext (Token.word.inj (List.cons.inj tail).1)
        cases nameEq
        cases (List.cons.inj (List.cons.inj (List.cons.inj tail).2).2).2
        obtain ⟨rfl, suffix⟩ := fieldsRead.deterministic otherFields
        exact ⟨rfl, (List.cons.inj suffix).2⟩
      · deny_declaration same
      · deny_declaration same
      · have tail := (List.cons.inj (List.cons.inj same).2).2
        have nameEq := Subtype.ext (Token.word.inj (List.cons.inj tail).1)
        cases nameEq
        cases (List.cons.inj (List.cons.inj (List.cons.inj tail).2).2).2
        obtain ⟨rfl, suffix⟩ := fieldsRead.deterministic otherFields
        exact ⟨rfl, (List.cons.inj suffix).2⟩
    | tagged otherExported => cases exported <;> cases otherExported <;> deny_declaration same
    | table item =>
      cases item with | mk otherExported => cases exported <;> cases otherExported <;> deny_declaration same
    | effectGroup item =>
      cases item with | mk otherExported => cases exported <;> cases otherExported <;> deny_declaration same
    | _ => cases exported <;> deny_declaration same
  | tagged exported name valid distinct firstRead tailRead =>
    generalize same : (taggedDeclarationPrefix exported ++ [Token.word name.val, assignment, openBrace] ++ _) =
      tokens at right
    cases right with
    | tagged otherExported otherName _ _ otherFirst otherTail =>
      cases exported <;> cases otherExported
      · have tail := (List.cons.inj (List.cons.inj same).2).2
        cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
        cases (List.cons.inj (List.cons.inj (List.cons.inj tail).2).2).2
        obtain ⟨rfl, rfl⟩ := firstRead.deterministic otherFirst
        obtain ⟨rfl, suffix⟩ := tailRead.deterministic otherTail
        exact ⟨rfl, (List.cons.inj suffix).2⟩
      · deny_declaration same
      · deny_declaration same
      · have tail := (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).2
        cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
        cases (List.cons.inj (List.cons.inj (List.cons.inj tail).2).2).2
        obtain ⟨rfl, rfl⟩ := firstRead.deterministic otherFirst
        obtain ⟨rfl, suffix⟩ := tailRead.deterministic otherTail
        exact ⟨rfl, (List.cons.inj suffix).2⟩
    | record otherExported => cases exported <;> cases otherExported <;> deny_declaration same
    | table item =>
      cases item with | mk otherExported => cases exported <;> cases otherExported <;> deny_declaration same
    | effectGroup item =>
      cases item with | mk otherExported => cases exported <;> cases otherExported <;> deny_declaration same
    | _ => cases exported <;> deny_declaration same
  | table item fieldsRead =>
    generalize same : (item.header.map PrintedToken.value ++ _) = tokens at right
    cases item with
    | mk exported name count fields valid distinct =>
      cases right with
      | table other otherFields =>
        cases other with
        | mk otherExported otherName otherCount otherMembers otherValid otherDistinct =>
          cases exported <;> cases otherExported
          · have tail := (List.cons.inj same).2
            cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
            have countTail := (List.cons.inj (List.cons.inj tail).2).2
            cases Token.natural.inj (List.cons.inj countTail).1
            have fieldsTail := (List.cons.inj (List.cons.inj countTail).2).2
            cases (List.cons.inj (List.cons.inj fieldsTail).2).2
            obtain ⟨rfl, suffix⟩ := fieldsRead.deterministic otherFields
            exact ⟨rfl, (List.cons.inj suffix).2⟩
          · deny_declaration same
          · deny_declaration same
          · have tail := (List.cons.inj (List.cons.inj same).2).2
            cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
            have countTail := (List.cons.inj (List.cons.inj tail).2).2
            cases Token.natural.inj (List.cons.inj countTail).1
            have fieldsTail := (List.cons.inj (List.cons.inj countTail).2).2
            cases (List.cons.inj (List.cons.inj fieldsTail).2).2
            obtain ⟨rfl, suffix⟩ := fieldsRead.deterministic otherFields
            exact ⟨rfl, (List.cons.inj suffix).2⟩
      | record otherExported => cases exported <;> cases otherExported <;> deny_declaration same
      | tagged otherExported => cases exported <;> cases otherExported <;> deny_declaration same
      | effectGroup other =>
        cases other with | mk otherExported => cases exported <;> cases otherExported <;> deny_declaration same
      | _ => cases exported <;> deny_declaration same
  | effectGroup item itemsRead =>
    generalize same : (item.header.map PrintedToken.value ++ _) = tokens at right
    cases item with
    | mk exported name written resolved checked =>
      cases right with
      | effectGroup other otherRead =>
        cases other with
        | mk otherExported otherName otherWritten otherResolved otherChecked =>
          cases exported <;> cases otherExported
          · have tail := (List.cons.inj same).2
            cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
            cases (List.cons.inj (List.cons.inj tail).2).2
            obtain ⟨rfl, suffix⟩ := EffectListReads.deterministic (read := CarrierEffectReads)
              CarrierEffectReads.deterministic CarrierEffectReads.not_closeBrace itemsRead otherRead
            cases Option.some.inj (checked.symm.trans otherChecked)
            exact ⟨rfl, (List.cons.inj suffix).2⟩
          · deny_declaration same
          · deny_declaration same
          · have tail := (List.cons.inj (List.cons.inj same).2).2
            cases Subtype.ext (Token.word.inj (List.cons.inj tail).1)
            cases (List.cons.inj (List.cons.inj tail).2).2
            obtain ⟨rfl, suffix⟩ := EffectListReads.deterministic (read := CarrierEffectReads)
              CarrierEffectReads.deterministic CarrierEffectReads.not_closeBrace itemsRead otherRead
            cases Option.some.inj (checked.symm.trans otherChecked)
            exact ⟨rfl, (List.cons.inj suffix).2⟩
      | record otherExported => cases exported <;> cases otherExported <;> deny_declaration same
      | tagged otherExported => cases exported <;> cases otherExported <;> deny_declaration same
      | table other =>
        cases other with | mk otherExported => cases exported <;> cases otherExported <;> deny_declaration same
      | _ => cases exported <;> deny_declaration same

  | environment name abi row secret =>
    generalize same : (LowLevel.environmentTokens name abi row secret ++ _) = tokens at right
    cases right with
    | environment otherName otherAbi otherRow otherSecret =>
      simp only [LowLevel.environmentTokens, List.cons_append, List.nil_append, List.cons.injEq,
        Token.word.injEq, true_and] at same
      obtain ⟨nameEq, abiEq, rowEq, tailEq⟩ := same
      cases Subtype.ext nameEq
      cases Katalog.DienstAbi.name_injective (String.toList_injective (Token.word.inj abiEq))
      cases Katalog.FirmwareZeile.name_injective (String.toList_injective (Token.word.inj rowEq))
      cases secret <;> cases otherSecret <;>
        simp only [Bool.false_eq_true, if_false, if_true, List.cons_append, List.nil_append,
          List.cons.injEq, eq_self, true_and] at tailEq
      · cases tailEq
        exact ⟨rfl, rfl⟩
      · exact absurd tailEq.1 (by intro impossible; cases impossible)
      · exact absurd tailEq.1 (by intro impossible; cases impossible)
      · cases tailEq
        exact ⟨rfl, rfl⟩
    | record exported => cases exported <;> deny_declaration same
    | tagged exported => cases exported <;> deny_declaration same
    | table item => cases item with | mk exported => cases exported <;> deny_declaration same
    | effectGroup item => cases item with | mk exported => cases exported <;> deny_declaration same
    | _ => deny_declaration same

  | asyncFunction args read ih =>
    obtain ⟨other, otherRead, rfl⟩ := right.async_inversion
    obtain ⟨declarations, rfl⟩ := ih otherRead
    have argsEq : some args.1 = some other.1 :=
      congrArg (fun decl : Declaration before => decl.2.functionArgs) declarations
    cases Subtype.ext (Option.some.inj argsEq)
    exact ⟨rfl, rfl⟩

-- Mirror StmtReads.disjoint_closeBrace using the nonempty declaration prefix.
theorem DeclReads.disjoint_end : ¬ DeclReads before [] tree rest := by
  intro read
  generalize h : ([] : List Token) = input at read
  cases read with
  | record exported => cases exported <;> cases h
  | tagged exported => cases exported <;> cases h
  | table item => cases item with | mk exported => cases exported <;> cases h
  | effectGroup item => cases item with | mk exported => cases exported <;> cases h
  | _ => cases h

-- Mirror StmtReads.consumes using the type, expression and block suffixes.
theorem DeclReads.consumes (read : DeclReads before input tree rest) : rest <:+ input := by
  have resultConsumes : ∀ {i : List Token} {r : Option WrittenType} {o : List Token},
      ResultReads before i r o → o <:+ i := by
    intro i r o h
    cases h with
    | absent _ => exact List.suffix_refl _
    | typed tr => exact tr.consumes.trans (List.suffix_cons _ _)
  have measureConsumes : ∀ (scope : Scope) {i : List Token} {m : Option (Measure scope)} {o : List Token},
      MeasureReads scope i m o → o <:+ i := by
    intro scope i m o h
    cases h with
    | absent _ => exact List.suffix_refl _
    | present m exprRead => exact exprRead.consumes.trans (List.suffix_cons _ _)
  induction read with
  | constant _ _ _ _ _ _ _ typeRead exprRead =>
      have h2 := (List.suffix_cons semicolon _).trans exprRead.consumes
      have h3 := h2.trans (List.suffix_cons assignment _)
      have h4 := h3.trans typeRead.consumes
      exact ((h4.trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
  | function _ _ _ _ parameters _ _ _ _ _ _ paramsRead resultRead effectRead measureRead vertragRead
      blockRead =>
      have h1 := blockRead.consumes
      have h2 := h1.trans (vertragRead.consumes)
      have h3 := h2.trans (measureConsumes (functionScope before parameters) measureRead)
      have h4 := (h3.trans effectRead.consumes).trans (resultConsumes resultRead)
      have h5 := h4.trans paramsRead.consumes
      exact ((h5.trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)

  | record exported name _ _ members =>
    refine ((List.suffix_cons _ _).trans members.consumes).trans ?_
    simpa only [List.append_assoc] using
      (List.suffix_append (recordDeclarationPrefix exported ++ [Token.word name.val, assignment, openBrace]) _)
  | tagged exported name _ _ first tail =>
    refine (((List.suffix_cons _ _).trans tail.consumes).trans first.consumes).trans ?_
    simpa only [List.append_assoc] using
      (List.suffix_append (taggedDeclarationPrefix exported ++ [Token.word name.val, assignment, openBrace]) _)
  | table item members =>
    exact ((List.suffix_cons _ _).trans members.consumes).trans (List.suffix_append _ _)
  | effectGroup item effects =>
    exact ((List.suffix_cons _ _).trans
      (EffectListReads.consumes CarrierEffectReads.consumes effects)).trans (List.suffix_append _ _)

  | environment name abi row secret => exact List.suffix_append _ _
  | asyncFunction _ _ ih => exact ih.trans (List.suffix_cons _ _)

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
    rcases hor with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hhead (by decide))
  have measureRead : MeasureReads (functionScope before parameters) afterEffects measure afterMeasure := by
    cases measure with
    | none =>
        apply MeasureReads.absent
        intro tail same
        obtain ⟨_, _, head, hor⟩ := vertragHead
        change afterMeasure = keyword "decreases" :: tail at same
        rw [head] at same
        have hhead := (List.cons.inj same).1
        rcases hor with rfl | rfl | rfl | rfl | rfl <;> exact absurd hhead (by decide)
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
