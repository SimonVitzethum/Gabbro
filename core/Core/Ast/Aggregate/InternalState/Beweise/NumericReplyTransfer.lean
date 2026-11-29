/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/NumericReplyTransfer.lean
  Subject:   THE TRANSFER OF A VALIDATED NUMERIC REPLY INTO THE RECEIVING FRAME (S9).
             The consume transaction moves the input cursor of exactly the receiving context;
             the refined value, provenance and frame update follow the two outcomes of the
             numerical test. Proved from `verbrauch_lokal`, `validateInteger` and `narrow`.
-/
module

public import Core.Ast.Aggregate.InternalState.Ingress

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

theorem numericReplyTransfer : NumericReplyTransferAussage := by
  intro c slot failure lo hi s ev pending valid raw translated number numeric
  have vl := Gabbro.Core.Maschine.Zustand.verbrauch_lokal s c
  simp only [consumeNumericReply]
  refine ⟨vl.2.1, vl.2.2, ?_⟩
  cases h : narrow lo hi number.zahl.wert with
  | none =>
    simp only [consumeNumericReply, validateInteger, h, Option.map_none, Aussen.ausAntwort,
      Gabbro.Core.Maschine.Zustand.verbrauche, Function.update_self, reduceCtorEq]
    exact ⟨trivial, trivial⟩
  | some refined =>
    have exactValue : refined.wert = number.zahl.wert := by
      unfold narrow at h
      split at h
      · cases h
        rfl
      · cases h
    simp only [consumeNumericReply, validateInteger, h, Option.map_some, Aussen.ausAntwort,
      Aussen.einzel, Gabbro.Core.Maschine.Zustand.verbrauche, Function.update_self,
      Gabbro.Core.Ast.Semantik.Rahmen.schreibe, reduceCtorEq]
    exact ⟨exactValue, trivial, trivial, trivial⟩

end Gabbro.Core.Ast.InternalState
