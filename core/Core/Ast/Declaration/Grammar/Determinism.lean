module

public import Core.Ast.Declaration.Grammar.Readers
public import Core.Ast.Declaration.Grammar.Inversion
public import Core.Ast.Declaration.Vertrag.Klauseln
public import Core.Ast.Declaration.Vertrag.Druck
import Core.Ast.Declaration.Members
import Core.Ast.Declaration.Grammar.EffectReaders

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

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

end Gabbro.Core.Ast
