/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypZusammenbau.lean
  Subject:   Assembly of the pinned numeric presence statements from the typed
             source building blocks. The guard-free expression walk replaces the
             runtime guard premise by the elaborated `WaechterFrei` premise; the
             elaboration-side duties are carried as explicit named hypotheses
             until `TypElab.lean` lands in dev. No definition, model or pinned
             statement changes.
 -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruckInduktion
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.PresencePartial
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.ExpressionOperands
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypRuf
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypLokal
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

variable {scope : Scope} {env : Umgebung scope} {slot : Nat}

/-- The array carrier and the decoded index of an array-index expression are
    present at its numeric head when the expression is guard-free. -/
theorem arrayIndex_operandPresence_ohne {element : Ty .value} {count : Nat}
    {lo hi : Int} (base : Expr scope (.array element count)) (index : Expr scope (.int lo hi))
    (lower : 0 ≤ lo) (upper : hi < (count : Int))
    (pre post : List Befehl) (frame : Rahmen) (entry : frame.pc = pre.length)
    (active : frame.Aktiv)
    (loaded : frame.laedt
      ((Expr.arrayIndex base index lower upper).LeseAnforderungen env))
    (frei : (Expr.arrayIndex base index lower upper).WaechterFrei env) :
    ∃ preHead,
      NumericExtraOperands preHead (.liesArray slot element count) ∧
      (∃ operands, NumericOperands preHead (.liesArray slot element count) = some operands) := by
  let tree := Expr.arrayIndex (count := count) (lo := lo) (hi := hi) base index lower upper
  let left := (expr slot base).code
  let right := (expr (slot + 1) index).code
  let headCode : List Befehl := [.liesArray slot element count]
  have shape : (expr slot tree).code = left ++ right ++ headCode := by rfl
  have loadedLeft : frame.laedt (base.LeseAnforderungen env) := fun i v mem =>
    loaded i v (by simpa only [tree, Expr.LeseAnforderungen] using List.mem_append_left _ mem)
  obtain ⟨mid, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_ohneWaechter slot base env frame loadedLeft active pre
      (right ++ headCode ++ post) entry frei.1
  have midLoaded : mid.laedt (index.LeseAnforderungen env) := by
    have all : mid.laedt ((base.LeseAnforderungen env ++ index.LeseAnforderungen env)) :=
      traceLeft.laedt (by simpa only [tree, Expr.LeseAnforderungen] using loaded)
    intro i v mem
    exact all i v (List.mem_append_right _ mem)
  have midActive : mid.Aktiv := traceLeft.aktiv active
  have midPC : mid.pc = (pre ++ left).length := by
    simpa only [List.length_append] using traceLeft.position
  obtain ⟨preHead, traceRight, valueRight⟩ :=
    expr_ergebnis_typ_ohneWaechter (slot + 1) index env mid midLoaded midActive
      (pre ++ left) (headCode ++ post) midPC frei.2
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
    present at its numeric head when the expression is guard-free. -/
theorem textIndex_operandPresence_ohne {capacity : Nat} {lo hi : Int}
    (base : Expr scope (.text capacity)) (offset : Expr scope (.int lo hi))
    (pre post : List Befehl) (frame : Rahmen) (entry : frame.pc = pre.length)
    (active : frame.Aktiv)
    (loaded : frame.laedt ((Expr.textIndex base offset).LeseAnforderungen env))
    (frei : (Expr.textIndex base offset).WaechterFrei env) :
    ∃ preHead,
      NumericExtraOperands preHead (.textIndex slot capacity) ∧
      (∃ operands, NumericOperands preHead (.textIndex slot capacity) = some operands) := by
  let tree := Expr.textIndex base offset
  let left := (expr slot base).code
  let right := (expr (slot + 1) offset).code
  let headCode : List Befehl := [.textIndex slot capacity]
  have shape : (expr slot tree).code = left ++ right ++ headCode := by rfl
  have loadedLeft : frame.laedt (base.LeseAnforderungen env) := fun i v mem =>
    loaded i v (by simpa only [tree, Expr.LeseAnforderungen] using List.mem_append_left _ mem)
  obtain ⟨mid, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_ohneWaechter slot base env frame loadedLeft active pre
      (right ++ headCode ++ post) entry frei.1
  have midLoaded : mid.laedt (offset.LeseAnforderungen env) := by
    have all : mid.laedt ((base.LeseAnforderungen env ++ offset.LeseAnforderungen env)) :=
      traceLeft.laedt (by simpa only [tree, Expr.LeseAnforderungen] using loaded)
    intro i v mem
    exact all i v (List.mem_append_right _ mem)
  have midActive : mid.Aktiv := traceLeft.aktiv active
  have midPC : mid.pc = (pre ++ left).length := by
    simpa only [List.length_append] using traceLeft.position
  obtain ⟨preHead, traceRight, valueRight⟩ :=
    expr_ergebnis_typ_ohneWaechter (slot + 1) offset env mid midLoaded midActive
      (pre ++ left) (headCode ++ post) midPC frei.2.1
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

end Gabbro.Core.Ast.InternalState
