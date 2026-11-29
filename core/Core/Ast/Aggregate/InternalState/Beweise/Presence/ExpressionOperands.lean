/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/ExpressionOperands.lean
  Subject:   Operand presence at the head of a typed source expression (S9).
             The sub-expressions that precede a numeric head write their result
             temporaries with values of their static source types. No definition,
             model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.DirectOperands
public import Core.Ast.Semantik.Auswertung
public import Core.Ast.Semantik.Runtime.ExpressionTrace
public import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The array carrier and the decoded index of an array-index expression are
    present at the instruction immediately before its numeric head. -/
theorem arrayIndex_operandPresence {scope : Scope} {element : Ty .value} {count : Nat}
    {lo hi : Int} (slot : Nat)
    (base : Expr scope (.array element count)) (index : Expr scope (.int lo hi))
    (lower : 0 ≤ lo) (upper : hi < count)
    (env : Umgebung scope) (frame : Rahmen) (typed : frame.traegt env) (active : frame.Aktiv)
    (pre post : List Befehl) (entry : frame.pc = pre.length)
    (checked : frame.WaechterHalten
      (pre ++ (expr slot (.arrayIndex base index lower upper)).code ++ post)) :
    ∃ preHead,
      NumericExtraOperands preHead (.liesArray slot element count) ∧
      (∃ operands, NumericOperands preHead (.liesArray slot element count) = some operands) := by
  let left := (expr slot base).code
  let right := (expr (slot + 1) index).code
  let headCode : List Befehl := [.liesArray slot element count]
  have shape : (expr slot (.arrayIndex base index lower upper)).code = left ++ right ++ headCode := by
    rfl
  have checkedFull : frame.WaechterHalten (pre ++ left ++ (right ++ headCode ++ post)) := by
    simpa only [shape, List.append_assoc] using checked
  have checkedLeft : frame.WaechterHalten (pre ++ left ++ (right ++ headCode ++ post)) := checkedFull
  obtain ⟨mid, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_am slot base env frame typed active pre
      (right ++ headCode ++ post) entry checkedLeft
  have midTyped : mid.traegt env := traceLeft.traegt typed
  have midActive : mid.Aktiv := traceLeft.aktiv active
  have midPC : mid.pc = (pre ++ left).length := by
    simpa only [List.length_append] using traceLeft.position
  have checkedRight : mid.WaechterHalten ((pre ++ left) ++ right ++ (headCode ++ post)) := by
    have after := checkedFull.after traceLeft.walk
    simpa only [List.append_assoc] using after
  obtain ⟨preHead, traceRight, valueRight⟩ :=
    expr_ergebnis_typ_am (slot + 1) index env mid midTyped midActive
      (pre ++ left) (headCode ++ post) midPC checkedRight
  have tempSlot : preHead.temp slot = some ⟨.array element count, Expr.wert env base⟩ := by
    exact (traceRight.lower slot (Nat.lt_succ_self slot)).trans valueLeft
  have tempIndex : preHead.temp (slot + 1) = some ⟨.int lo hi, Expr.wert env index⟩ := valueRight
  refine ⟨preHead, ?_, ?_⟩
  · dsimp only [NumericExtraOperands]
    refine ⟨Expr.wert env base, ?_⟩
    rw [tempSlot, Option.bind_some, wertAls_selbst]
  · have ganz : preHead.ganz (slot + 1) = some (Expr.wert env index).wert := by
      simp only [Rahmen.ganz, Rahmen.zahl, tempIndex, alsGanzzahl, Option.bind_some, Option.map_some]
    refine ⟨[Span.index (Expr.wert env index).wert count], ?_⟩
    simp only [NumericOperands, numericOperandDecoder, ganz,
      Option.bind_some, pure, Option.pure_def]
    rfl

/-- The text carrier and the decoded offset of a text-index expression are
    present at the instruction immediately before its numeric head. -/
theorem textIndex_operandPresence {scope : Scope} {capacity : Nat} {lo hi : Int} (slot : Nat)
    (base : Expr scope (.text capacity)) (offset : Expr scope (.int lo hi))
    (env : Umgebung scope) (frame : Rahmen) (typed : frame.traegt env) (active : frame.Aktiv)
    (pre post : List Befehl) (entry : frame.pc = pre.length)
    (checked : frame.WaechterHalten
      (pre ++ (expr slot (.textIndex base offset)).code ++ post)) :
    ∃ preHead,
      NumericExtraOperands preHead (.textIndex slot capacity) ∧
      (∃ operands, NumericOperands preHead (.textIndex slot capacity) = some operands) := by
  let left := (expr slot base).code
  let right := (expr (slot + 1) offset).code
  let headCode : List Befehl := [.textIndex slot capacity]
  have shape : (expr slot (.textIndex base offset)).code = left ++ right ++ headCode := by rfl
  have checkedFull : frame.WaechterHalten (pre ++ left ++ (right ++ headCode ++ post)) := by
    simpa only [shape, List.append_assoc] using checked
  obtain ⟨mid, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_am slot base env frame typed active pre
      (right ++ headCode ++ post) entry checkedFull
  have midTyped : mid.traegt env := traceLeft.traegt typed
  have midActive : mid.Aktiv := traceLeft.aktiv active
  have midPC : mid.pc = (pre ++ left).length := by
    simpa only [List.length_append] using traceLeft.position
  have checkedRight : mid.WaechterHalten ((pre ++ left) ++ right ++ (headCode ++ post)) := by
    have after := checkedFull.after traceLeft.walk
    simpa only [List.append_assoc] using after
  obtain ⟨preHead, traceRight, valueRight⟩ :=
    expr_ergebnis_typ_am (slot + 1) offset env mid midTyped midActive
      (pre ++ left) (headCode ++ post) midPC checkedRight
  have tempSlot : preHead.temp slot = some ⟨.text capacity, Expr.wert env base⟩ := by
    exact (traceRight.lower slot (Nat.lt_succ_self slot)).trans valueLeft
  have tempOffset : preHead.temp (slot + 1) = some ⟨.int lo hi, Expr.wert env offset⟩ := valueRight
  refine ⟨preHead, ?_, ?_⟩
  · simp only [NumericExtraOperands]
  · have text : (preHead.temp slot).bind (wertAls (.text capacity)) = some (Expr.wert env base) := by
      rw [tempSlot, Option.bind_some, wertAls_selbst]
    have ganz : preHead.ganz (slot + 1) = some (Expr.wert env offset).wert := by
      simp only [Rahmen.ganz, Rahmen.zahl, tempOffset, alsGanzzahl, Option.bind_some, Option.map_some]
    refine ⟨[Span.index (Expr.wert env offset).wert (Expr.wert env base).bytes.size], ?_⟩
    simp only [NumericOperands, numericOperandDecoder, text, ganz,
      Option.bind_some, pure, Option.pure_def]
    rfl

/-- The text carrier and the two decoded endpoints of a substring expression
    are present at the instruction immediately before its numeric head. -/
theorem substring_operandPresence {scope : Scope} {capacity : Nat} {lo₁ hi₁ lo₂ hi₂ : Int} (slot : Nat)
    (base : Expr scope (.text capacity)) (first : Expr scope (.int lo₁ hi₁))
    (last : Expr scope (.int lo₂ hi₂))
    (env : Umgebung scope) (frame : Rahmen) (typed : frame.traegt env) (active : frame.Aktiv)
    (pre post : List Befehl) (entry : frame.pc = pre.length)
    (checked : frame.WaechterHalten
      (pre ++ (expr slot (.substring base first last)).code ++ post)) :
    ∃ preHead,
      NumericExtraOperands preHead (.substring slot capacity) ∧
      (∃ operands, NumericOperands preHead (.substring slot capacity) = some operands) := by
  let left := (expr slot base).code
  let middle := (expr (slot + 1) first).code
  let right := (expr (slot + 2) last).code
  let headCode : List Befehl := [.substring slot capacity]
  have shape : (expr slot (.substring base first last)).code = left ++ middle ++ right ++ headCode := by rfl
  have checkedFull : frame.WaechterHalten (pre ++ left ++ (middle ++ right ++ headCode ++ post)) := by
    simpa only [shape, List.append_assoc] using checked
  obtain ⟨mid1, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_am slot base env frame typed active pre
      (middle ++ right ++ headCode ++ post) entry checkedFull
  have mid1Typed : mid1.traegt env := traceLeft.traegt typed
  have mid1Active : mid1.Aktiv := traceLeft.aktiv active
  have mid1PC : mid1.pc = (pre ++ left).length := by
    simpa only [List.length_append] using traceLeft.position
  have checkedMiddle : mid1.WaechterHalten ((pre ++ left) ++ middle ++ (right ++ headCode ++ post)) := by
    have after := checkedFull.after traceLeft.walk
    simpa only [List.append_assoc] using after
  obtain ⟨mid2, traceMiddle, valueMiddle⟩ :=
    expr_ergebnis_typ_am (slot + 1) first env mid1 mid1Typed mid1Active
      (pre ++ left) (right ++ headCode ++ post) mid1PC checkedMiddle
  have mid2Typed : mid2.traegt env := traceMiddle.traegt mid1Typed
  have mid2Active : mid2.Aktiv := traceMiddle.aktiv mid1Active
  have mid2PC : mid2.pc = (pre ++ left ++ middle).length := by
    simpa only [List.length_append] using traceMiddle.position
  have checkedRight : mid2.WaechterHalten ((pre ++ left ++ middle) ++ right ++ (headCode ++ post)) := by
    have after := checkedMiddle.after traceMiddle.walk
    simpa only [List.append_assoc] using after
  obtain ⟨preHead, traceRight, valueRight⟩ :=
    expr_ergebnis_typ_am (slot + 2) last env mid2 mid2Typed mid2Active
      (pre ++ left ++ middle) (headCode ++ post) mid2PC checkedRight
  have tempSlot : preHead.temp slot = some ⟨.text capacity, Expr.wert env base⟩ := by
    have l1 : mid2.temp slot = mid1.temp slot :=
      traceMiddle.lower slot (by omega)
    have l2 : preHead.temp slot = mid2.temp slot :=
      traceRight.lower slot (by omega)
    exact l2.trans (l1.trans valueLeft)
  have tempFirst : preHead.temp (slot + 1) = some ⟨.int lo₁ hi₁, Expr.wert env first⟩ := by
    exact (traceRight.lower (slot + 1) (by omega)).trans valueMiddle
  have tempLast : preHead.temp (slot + 2) = some ⟨.int lo₂ hi₂, Expr.wert env last⟩ := valueRight
  refine ⟨preHead, ?_, ?_⟩
  · simp only [NumericExtraOperands]
  · have text : (preHead.temp slot).bind (wertAls (.text capacity)) = some (Expr.wert env base) := by
      rw [tempSlot, Option.bind_some, wertAls_selbst]
    have ganzFirst : preHead.ganz (slot + 1) = some (Expr.wert env first).wert := by
      simp only [Rahmen.ganz, Rahmen.zahl, tempFirst, alsGanzzahl, Option.bind_some, Option.map_some]
    have ganzLast : preHead.ganz (slot + 2) = some (Expr.wert env last).wert := by
      simp only [Rahmen.ganz, Rahmen.zahl, tempLast, alsGanzzahl, Option.bind_some, Option.map_some]
    refine ⟨[⟨(Expr.wert env first).wert, (Expr.wert env last).wert,
      (Expr.wert env base).bytes.size⟩], ?_⟩
    simp only [NumericOperands, numericOperandDecoder, text, ganzFirst, ganzLast,
      Option.bind_some, pure, Option.pure_def]
    rfl

/-- The text carrier of a text-length expression is present at the instruction
    immediately before its numeric head. -/
theorem textLength_operandPresence {scope : Scope} {capacity : Nat} (slot : Nat)
    (base : Expr scope (.text capacity))
    (env : Umgebung scope) (frame : Rahmen) (typed : frame.traegt env) (active : frame.Aktiv)
    (pre post : List Befehl) (entry : frame.pc = pre.length)
    (checked : frame.WaechterHalten
      (pre ++ (expr slot (.textLength base)).code ++ post)) :
    ∃ preHead,
      NumericExtraOperands preHead (.textLength slot capacity) ∧
      (∃ operands, NumericOperands preHead (.textLength slot capacity) = some operands) := by
  let left := (expr slot base).code
  let headCode : List Befehl := [.textLength slot capacity]
  have shape : (expr slot (.textLength base)).code = left ++ headCode := by rfl
  have checkedFull : frame.WaechterHalten (pre ++ left ++ headCode ++ post) := by
    simpa only [shape, List.append_assoc] using checked
  obtain ⟨preHead, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_am slot base env frame typed active pre
      (headCode ++ post) entry (by simpa only [List.append_assoc] using checkedFull)
  have tempSlot : preHead.temp slot = some ⟨.text capacity, Expr.wert env base⟩ := valueLeft
  refine ⟨preHead, ?_, ?_⟩
  · simp only [NumericExtraOperands]
  · have text : (preHead.temp slot).bind (wertAls (.text capacity)) = some (Expr.wert env base) := by
      rw [tempSlot, Option.bind_some, wertAls_selbst]
    refine ⟨[Span.length (Expr.wert env base).bytes.size capacity], ?_⟩
    simp only [NumericOperands, numericOperandDecoder, text,
      Option.bind_some, pure, Option.pure_def]
    rfl

/-- The slot and drop forms need no typed carrier beyond the frame itself. -/
theorem slotForm_extraOperands (frame : Rahmen) (b : Befehl)
    (shape : b = .lesen 0 0 ∨ (∃ n, b = .blockEnde n)) :
    NumericExtraOperands frame b := by
  rcases shape with rfl | ⟨n, rfl⟩ <;> simp only [NumericExtraOperands]

/-- The decoded operands of every slot form are independent of the temporaries. -/
theorem slotForm_decoded (frame : Rahmen) (b : Befehl)
    (shape : (∃ dst index, b = .lesen dst index) ∨
      (∃ src index type, b = .zuweisen src index type) ∨
      (∃ src index name labels types field, b = .setzeRecordFeld src index name labels types field) ∨
      (∃ n, b = .blockEnde n)) :
    ∃ operands, NumericOperands frame b = some operands := by
  rcases shape with ⟨dst, index, rfl⟩ | ⟨src, index, type, rfl⟩ |
    ⟨src, index, name, labels, types, field, rfl⟩ | ⟨n, rfl⟩
  · refine ⟨[Span.index index frame.lokale.length], ?_⟩
    rfl
  · refine ⟨[Span.index index frame.lokale.length], ?_⟩
    rfl
  · refine ⟨[Span.index index frame.lokale.length], ?_⟩
    rfl
  · refine ⟨[Span.length n frame.lokale.length], ?_⟩
    rfl

end Gabbro.Core.Ast.InternalState
