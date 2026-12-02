module

public import Core.Ast.Declaration.Grammar.Readers
public import Core.Ast.Declaration.Vertrag.Klauseln
public import Core.Ast.Declaration.Vertrag.Druck
import Core.Ast.Declaration.Members
import Core.Ast.Declaration.Grammar.EffectReaders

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

theorem DeclReads.async_inversion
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

end Gabbro.Core.Ast
