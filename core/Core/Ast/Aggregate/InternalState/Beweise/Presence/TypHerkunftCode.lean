/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypHerkunftCode.lean
  Subject:   Static origin of guarded numeric commands through source statements,
             declarations and a whole unit. Every such command in the emitted
             code comes from a source expression embedded at a known offset.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypHerkunftExpr

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem args_numerischHerkunft (slot : Nat) (args : List (TypedExpr scope)) :
    NumerischHerkunft (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact NumerischHerkunft.nil
  | cons arg args ih =>
      simp only [argsCode, Fragment.anhaengen]
      exact NumerischHerkunft.append (NumerischHerkunft.ausdruck arg.2 slot) (ih (slot + 1))

private theorem option_operand_numerischHerkunft (slot : Nat)
    (value : OptionInitializer scope count) : NumerischHerkunft (optionOperand slot value).code := by
  cases value with
  | absent => exact NumerischHerkunft.nil
  | present value _ => exact NumerischHerkunft.ausdruck value slot

private theorem option_numerischHerkunft (slot : Nat) (value : OptionInitializer scope count) :
    NumerischHerkunft (optionCode slot value).code := by
  cases value with
  | absent =>
      simp only [optionCode, optionOperand, optionInstruction, Fragment.anhaengen,
        Fragment.einzel, Fragment.leer, List.nil_append]
      exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])
  | present value _ =>
      simp only [optionCode, optionOperand, optionInstruction, Fragment.anhaengen,
        Fragment.einzel]
      apply NumerischHerkunft.append
      · exact NumerischHerkunft.ausdruck value slot
      · exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem access_numerischHerkunft (form : Access before after) :
    NumerischHerkunft (accessCode form).code := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact NumerischHerkunft.ausdruck _ _
      | apply NumerischHerkunft.append
      | exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem narrow_test_list_numerischHerkunft (source : Nat) (lower upper : Int)
    (flen : Nat) : NumerischHerkunft (narrowTest source lower upper flen) := by
  intro pc b hpc head
  have mem : b ∈ narrowTest source lower upper flen :=
    List.mem_iff_getElem?.mpr ⟨pc, hpc⟩
  have hfalse : IstAusdruckskopf b = false :=
    narrowTest_all (fun b => IstAusdruckskopf b = false)
      (by simp only [IstAusdruckskopf])
      (by cases lower <;> simp only [signedLiteral, IstAusdruckskopf])
      (by cases upper <;> simp only [signedLiteral, IstAusdruckskopf])
      (by simp only [IstAusdruckskopf])
      (by simp only [IstAusdruckskopf])
      (by simp only [IstAusdruckskopf])
      (by simp only [IstAusdruckskopf])
      (by simp only [IstAusdruckskopf]) b mem
  rw [hfalse] at head
  cases head

private theorem narrow_test_record_numerischHerkunft (source : Nat) (lower upper : Int)
    (flen : Nat) :
    NumerischHerkunft ({ Fragment.leer with code := narrowTest source lower upper flen } : Fragment).code := by
  change NumerischHerkunft (narrowTest source lower upper flen)
  exact narrow_test_list_numerischHerkunft source lower upper flen

private theorem narrow_failure_numerischHerkunft (failure : NarrowFailure result scope) :
    NumerischHerkunft (narrowFailureCode failure).code := by
  cases failure with
  | void => exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])
  | value _ payload _ =>
      simp only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel]
      apply NumerischHerkunft.append
      · exact NumerischHerkunft.ausdruck payload 0
      · exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem narrow_numerischHerkunft (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) :
    NumerischHerkunft (narrowCode source lower upper failure).code := by
  let testLen := (narrowFailureCode failure).code.length
  have htest : NumerischHerkunft (narrowTest source.index lower upper testLen) :=
    narrow_test_list_numerischHerkunft source.index lower upper testLen
  simp only [narrowCode, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
    Fragment.mitScope, List.nil_append]
  apply NumerischHerkunft.append
  · apply NumerischHerkunft.append
    · exact htest
    · exact narrow_failure_numerischHerkunft _
  · exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem stmt_numerischHerkunft (tree : Stmt result before after) :
    NumerischHerkunft (stmt tree).code := by
  refine @Stmt.rec result
    (fun _ _ t => NumerischHerkunft (stmt t).code)
    (fun _ _ t => NumerischHerkunft (block t).code)
    (fun _ t => NumerischHerkunft (bracedBlock t).code)
    (fun _ _ _ _ t => NumerischHerkunft (variantArms t).body.code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    before after tree
  all_goals
    intros
    try simp only [stmt, callCode, callInstruction, measurePrologue, functionCode,
      argsCode, optionCode, optionInstruction, block, bracedBlock, variantArms,
      MatchCode.prepend, narrowCode, narrowFailureCode,
      Fragment.mitScope_code, Fragment.mitGrenzen_code,
      Fragment.anhaengen, Fragment.einzel, Fragment.leer, List.nil_append]
    repeat' first
      | exact NumerischHerkunft.nil
      | exact NumerischHerkunft.ausdruck _ _
      | apply NumerischHerkunft.append
      | exact NumerischHerkunft.einzeln _
          (by simp only [IstAusdruckskopf, whileInstruction, forInstruction])
      | exact args_numerischHerkunft _ _
      | exact option_numerischHerkunft _ _
      | exact option_operand_numerischHerkunft _ _
      | exact access_numerischHerkunft _
      | exact narrow_failure_numerischHerkunft _
      | apply narrow_test_record_numerischHerkunft
      | assumption

private theorem block_numerischHerkunft (tree : Block result before after) :
    NumerischHerkunft (block tree).code := by
  match tree with
  | Block.done => exact NumerischHerkunft.nil
  | Block.step first rest =>
      simp only [block, Fragment.anhaengen]
      exact NumerischHerkunft.append (stmt_numerischHerkunft first)
        (block_numerischHerkunft rest)
termination_by sizeOf tree

private theorem braced_numerischHerkunft (tree : BracedBlock result before) :
    NumerischHerkunft (bracedBlock tree).code := by
  cases tree with
  | braces body =>
      simp only [bracedBlock, Fragment.mitScope, Fragment.anhaengen, Fragment.einzel]
      apply NumerischHerkunft.append
      · exact block_numerischHerkunft body
      · exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem arms_numerischHerkunft
    (arms : VariantArms result scope allowed labels payloads) :
    NumerischHerkunft (variantArms arms).body.code := by
  match arms with
  | VariantArms.done => exact NumerischHerkunft.nil
  | VariantArms.nullary label _ body rest =>
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope]
      repeat' first
        | apply NumerischHerkunft.append
        | exact braced_numerischHerkunft _
        | exact arms_numerischHerkunft rest
        | exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])
  | VariantArms.payload label binder _ body rest =>
      simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope]
      repeat' first
        | apply NumerischHerkunft.append
        | exact braced_numerischHerkunft _
        | exact arms_numerischHerkunft rest
        | exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])
  | VariantArms.wildcard body _ _ =>
      simp only [variantArms, Fragment.mitScope]
      exact braced_numerischHerkunft body
termination_by sizeOf arms

private theorem functionCode_numerischHerkunft (result : Option WrittenType)
    (measure : Option (Measure scope)) (body : BracedBlock (writtenResult result) scope) :
    NumerischHerkunft (functionCode result measure body).code := by
  cases measure with
  | none =>
      simp only [functionCode, measurePrologue, Fragment.anhaengen, Fragment.einzel,
        Fragment.leer, Fragment.mitScope_code, List.nil_append]
      apply NumerischHerkunft.append
      · exact braced_numerischHerkunft body
      · exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])
  | some m =>
      simp only [functionCode, measurePrologue, Fragment.anhaengen, Fragment.einzel,
        Fragment.leer, Fragment.mitScope_code]
      repeat' first
        | apply NumerischHerkunft.append
        | exact NumerischHerkunft.ausdruck m.expression 0
        | exact braced_numerischHerkunft _
        | exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem measurePrologue_numerischHerkunft (measure : Option (Measure scope)) :
    NumerischHerkunft (measurePrologue measure).code := by
  cases measure with
  | none => exact NumerischHerkunft.nil
  | some m =>
      simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel]
      apply NumerischHerkunft.append
      · exact NumerischHerkunft.ausdruck m.expression 0
      · exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

private theorem herkunft_alle_nichtkopf (code : List Befehl)
    (h : ∀ b ∈ code, IstAusdruckskopf b = false) : NumerischHerkunft code := by
  intro pc b hpc head
  have hb : b ∈ code := List.mem_iff_getElem?.mpr ⟨pc, hpc⟩
  have hfalse := h b hb
  rw [hfalse] at head
  cases head

private theorem asyncVorbereitung_numerischHerkunft (name : Identifier)
    (params : List (Ty .value)) :
    NumerischHerkunft (Befehl.lesen 0 0 :: Befehl.blockEnde 1 :: asyncPollPrologue name params 0) := by
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncColdCall.ofParameters,
    AsyncFrameLayout.resume, AsyncFrameLayout.clearDispatch]
  apply herkunft_alle_nichtkopf
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [IstAusdruckskopf]

private theorem decl_numerischHerkunft {before after : Scope} (tree : Decl before after) :
    NumerischHerkunft (decl tree).code := by
  cases tree <;>
    simp only [decl, Fragment.mitGrenzen_code, Fragment.mitScope_code,
      Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      asyncFunctionFragment, asyncPollBody, asyncPollPrologue, List.nil_append]
  all_goals
    repeat' first
      | apply NumerischHerkunft.append
      | exact NumerischHerkunft.ausdruck _ _
      | exact functionCode_numerischHerkunft _ _ _
      | exact braced_numerischHerkunft _
      | exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf,
          functionInstruction, tableInstruction, asyncFunctionHeader,
          Fragment.functionHeader, AsyncFrameLayout.resume, AsyncFrameLayout.clearDispatch])
      | exact measurePrologue_numerischHerkunft _
      | exact asyncVorbereitung_numerischHerkunft _ _

private theorem unitBody_numerischHerkunft {before after : Scope} (tree : UnitBody before after) :
    NumerischHerkunft (unitBody tree).code := by
  induction tree with
  | done => exact NumerischHerkunft.nil
  | step first rest ih =>
      simp only [unitBody, Fragment.anhaengen]
      exact NumerischHerkunft.append (decl_numerischHerkunft first) ih

theorem programm_numerischHerkunft (u : Ast.Unit) : NumerischHerkunft (programm u).code := by
  simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel]
  repeat' first
    | apply NumerischHerkunft.append
    | exact unitBody_numerischHerkunft _
    | exact NumerischHerkunft.einzeln _ (by simp only [IstAusdruckskopf])

/-- The static origin bridge for a whole source unit: every guarded numeric
    command in the installed code comes from a source expression at a known
    offset inside a statement or declaration of the unit. -/
theorem fragment_unit_numerischHerkunft (tree : Ast.Unit) :
    NumerischHerkunft (fragment .unit tree).code := by
  simpa only [fragment, programmMitInvarianten] using programm_numerischHerkunft tree

end Gabbro.Core.Ast.InternalState
