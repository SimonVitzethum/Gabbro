/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/LoweringAgreement.lean
  Subject:   The internal numeric lowering obligation is the conjunction of the
             already proved bounds and slot transfer with the three direct transfer
             equalities at the reference evaluator. The direct equalities are proved
             here from the executable instruction definitions; nothing is assumed
             and no definition or statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.StaticCheck

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem directArrayReadProof : DirectArrayReadAussage := by
  intro frame base element count values index nonnegative inBounds tempH zahlH
  have notNegative : ¬ index.zahl.wert < 0 := by omega
  cases htemp : frame.temp base with
  | none =>
      simp only [htemp, Option.bind_none] at tempH
      cases tempH
  | some d =>
      cases hwd : (wertAls (.array element count) d : Option (Vector (Wert element) count)) with
      | none =>
          simp only [htemp, Option.bind_some, hwd] at tempH
          cases tempH
      | some values' =>
          simp only [htemp, Option.bind_some, hwd, Option.some.injEq] at tempH
          subst values
          simp only [Befehl.auswerten, lowerArrayRead, htemp, hwd, zahlH, Option.bind_some,
            if_neg notNegative, dif_pos inBounds]
          rfl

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

theorem internalNumericLowering : InternalNumericLoweringAussage := by
  exact ⟨internalNumericBounds, directArrayReadProof, directTextReadProof,
    directSliceProof, directSlotLowering⟩

end Gabbro.Core.Ast.InternalState
