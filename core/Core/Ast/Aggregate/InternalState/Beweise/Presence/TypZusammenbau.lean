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

/-- The text carrier and the two decoded endpoints of a substring expression
    are present at its numeric head when the expression is guard-free. -/
theorem substring_operandPresence_ohne {capacity : Nat} {lo₁ hi₁ lo₂ hi₂ : Int}
    (base : Expr scope (.text capacity)) (first : Expr scope (.int lo₁ hi₁))
    (last : Expr scope (.int lo₂ hi₂))
    (pre post : List Befehl) (frame : Rahmen) (entry : frame.pc = pre.length)
    (active : frame.Aktiv)
    (loaded : frame.laedt ((Expr.substring base first last).LeseAnforderungen env))
    (frei : (Expr.substring base first last).WaechterFrei env) :
    ∃ preHead,
      NumericExtraOperands preHead (.substring slot capacity) ∧
      (∃ operands, NumericOperands preHead (.substring slot capacity) = some operands) := by
  let tree := Expr.substring base first last
  let left := (expr slot base).code
  let middle := (expr (slot + 1) first).code
  let right := (expr (slot + 2) last).code
  let headCode : List Befehl := [.substring slot capacity]
  have loadedLeft : frame.laedt (base.LeseAnforderungen env) := fun i v mem =>
    loaded i v (by
      simp only [tree, Expr.LeseAnforderungen, List.mem_append]
      exact Or.inl (Or.inl mem))
  obtain ⟨mid1, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_ohneWaechter slot base env frame loadedLeft active pre
      (middle ++ right ++ headCode ++ post) entry frei.1
  have allMid1 : mid1.laedt
      (base.LeseAnforderungen env ++ first.LeseAnforderungen env ++ last.LeseAnforderungen env) :=
    traceLeft.laedt (by simpa only [tree, Expr.LeseAnforderungen] using loaded)
  have loadedMiddle : mid1.laedt (first.LeseAnforderungen env) := fun i v mem =>
    allMid1 i v (by simp only [List.mem_append]; exact Or.inl (Or.inr mem))
  have mid1Active : mid1.Aktiv := traceLeft.aktiv active
  have mid1PC : mid1.pc = (pre ++ left).length := by
    simpa only [List.length_append] using traceLeft.position
  obtain ⟨mid2, traceMiddle, valueMiddle⟩ :=
    expr_ergebnis_typ_ohneWaechter (slot + 1) first env mid1 loadedMiddle mid1Active
      (pre ++ left) (right ++ headCode ++ post) mid1PC frei.2.1
  have allMid2 : mid2.laedt
      (base.LeseAnforderungen env ++ first.LeseAnforderungen env ++ last.LeseAnforderungen env) :=
    traceMiddle.laedt allMid1
  have loadedRight : mid2.laedt (last.LeseAnforderungen env) := fun i v mem =>
    allMid2 i v (by simp only [List.mem_append]; exact Or.inr (Or.inr mem))
  have mid2Active : mid2.Aktiv := traceMiddle.aktiv mid1Active
  have mid2PC : mid2.pc = (pre ++ left ++ middle).length := by
    simpa only [List.length_append] using traceMiddle.position
  obtain ⟨preHead, traceRight, valueRight⟩ :=
    expr_ergebnis_typ_ohneWaechter (slot + 2) last env mid2 loadedRight mid2Active
      (pre ++ left ++ middle) (headCode ++ post) mid2PC frei.2.2.1
  have tempSlot : preHead.temp slot = some ⟨.text capacity, Expr.wert env base⟩ := by
    have l1 : mid2.temp slot = mid1.temp slot := traceMiddle.lower slot (by omega)
    have l2 : preHead.temp slot = mid2.temp slot := traceRight.lower slot (by omega)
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

/-- The text carrier of a text-length expression is present at its numeric head
    when the expression is guard-free. -/
theorem textLength_operandPresence_ohne {capacity : Nat}
    (base : Expr scope (.text capacity))
    (pre post : List Befehl) (frame : Rahmen) (entry : frame.pc = pre.length)
    (active : frame.Aktiv)
    (loaded : frame.laedt ((Expr.textLength base).LeseAnforderungen env))
    (frei : (Expr.textLength base).WaechterFrei env) :
    ∃ preHead,
      NumericExtraOperands preHead (.textLength slot capacity) ∧
      (∃ operands, NumericOperands preHead (.textLength slot capacity) = some operands) := by
  let tree := Expr.textLength base
  let left := (expr slot base).code
  let headCode : List Befehl := [.textLength slot capacity]
  obtain ⟨preHead, traceLeft, valueLeft⟩ :=
    expr_ergebnis_typ_ohneWaechter slot base env frame (by
      simpa only [tree, Expr.LeseAnforderungen] using loaded) active pre
      (headCode ++ post) entry (by simpa only [tree, Expr.WaechterFrei] using frei)
  have tempSlot : preHead.temp slot = some ⟨.text capacity, Expr.wert env base⟩ := valueLeft
  refine ⟨preHead, ?_, ?_⟩
  · simp only [NumericExtraOperands]
  · have text : (preHead.temp slot).bind (wertAls (.text capacity)) = some (Expr.wert env base) := by
      rw [tempSlot, Option.bind_some, wertAls_selbst]
    refine ⟨[Span.length (Expr.wert env base).bytes.size capacity], ?_⟩
    simp only [NumericOperands, numericOperandDecoder, text,
      Option.bind_some, pure, Option.pure_def]
    rfl

/-- The elaboration-side duties that the parallel `TypElab.lean` discharges.
    Until that module lands they are carried here as explicit named hypotheses. -/
structure TypElabPraemissen (tree : Ast.Unit) : Prop where
  /-- A local-free jump keeps its source scope at the target. -/
  sprungZielScope :
    let p := fragment .unit tree
    ∀ (b : Befehl) (r : Rahmen) (live : Nat → Bool),
      p.code[r.pc]? = some b → IstLokalfreierSprung b = true →
      p.quellScopeAt (b.auswerten r live).pc = p.quellScopeAt r.pc
  /-- The declaration constants occupy the top of the caller's global store,
      typed with the bindings of the caller's source scope. -/
  konstantenInGlobale :
    ∀ (before : Scope) (callee : Funktion) (r : Rahmen),
      callee.konstanten ≤ r.globale.length ∧
      ∀ {t : Ty .value} (ref : Local before t), ∃ w : Wert t,
        r.globale[(r.globale.length - callee.konstanten) + ref.index]? = some (some ⟨t, w⟩)
  /-- Every source text-index expression satisfies the two checker bounds. -/
  textIndexWaechterFrei :
    ∀ {s : Scope} (env : Umgebung s) {c : Nat} {lo hi : Int}
      (base : Expr s (.text c)) (offset : Expr s (.int lo hi)),
      (Expr.textIndex base offset).WaechterFrei env
  /-- Every source substring expression satisfies the two checker bounds. -/
  substringWaechterFrei :
    ∀ {s : Scope} (env : Umgebung s) {c : Nat} {lo₁ hi₁ lo₂ hi₂ : Int}
      (base : Expr s (.text c)) (first : Expr s (.int lo₁ hi₁))
      (last : Expr s (.int lo₂ hi₂)),
      (Expr.substring base first last).WaechterFrei env

end Gabbro.Core.Ast.InternalState
