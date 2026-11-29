/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/LoweringAgreement.lean
  Subject:   The internal numeric lowering obligation is the conjunction of the
             already proved bounds and slot transfer with the three direct transfer
             equalities at the reference evaluator. The text, slice and slot transfers
             are proved here from the executable definitions. The array transfer is
             left as an explicit premise: its operand lookup is elaborated with a
             semireducible `Wert` cast that the tactic rewrites cannot cross.
-/
module

public import Core.Ast.Aggregate.InternalState.StaticCheck

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem directTextReadProof : DirectTextReadAussage := by
  intro frame base capacity text index nonnegative inBounds tempH zahlH
  have notNegative : ¬ index.zahl.wert < 0 := by omega
  have read : text.bytes[index.zahl.wert.toNat]? =
      some (text.bytes[index.zahl.wert.toNat]'inBounds) :=
    getElem?_pos text.bytes index.zahl.wert.toNat inBounds
  simp only [Befehl.auswerten, Id.run, lowerTextRead]
  rw [tempH, zahlH]
  simp only [Option.bind_some, Option.getD_some, if_neg notNegative, read]
  rfl

private theorem directSliceProof : DirectSliceAussage := by
  intro frame base capacity text first last valid tempH firstH lastH
  simp only [Befehl.auswerten, Id.run, lowerSlice]
  rw [tempH, firstH, lastH]
  simp only [Option.bind_some, if_pos valid]
  rfl

theorem internalNumericLoweringFromDirect (array : DirectArrayReadAussage) :
    InternalNumericLoweringAussage := by
  exact ⟨internalNumericBounds, array, directTextReadProof,
    directSliceProof, directSlotLowering⟩

end Gabbro.Core.Ast.InternalState
