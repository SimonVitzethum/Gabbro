module

public import Core.Ast.Aggregate.InternalState.StaticCheck
public import Core.Ast.Declaration.UnitCalls
public import Core.Ast.Declaration.FutureOwnershipSource

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

/-- The rows emitted for the already classified numeric transfers. The
    forward-prefix hull is used only in code with checked forward control. -/
def sourceNumericFacts (tree : Ast.Unit) : Nat → Option (List NumericFact) :=
  let p := fragment .unit tree
  let code := p.code.toArray
  let forward := p.code.all vorwaertsBefehl
  let localExtent pc := (p.quellScopeAt pc).map fun scope => Interval.point scope.length
  fun pc => do
    let instruction ← code[pc]?
    let row ← match instruction with
      | .lesen _ index | .zuweisen _ index _ | .setzeRecordFeld _ index .. =>
        (localExtent pc).map (.index (Interval.point index))
      | .blockEnde count =>
        (localExtent pc).map fun extent =>
          .span ⟨Interval.point 0, Interval.point count, extent⟩
      | .textLength _ capacity =>
        some (.span ⟨Interval.point 0, ⟨0, capacity⟩, Interval.point capacity⟩)
      | .liesArray .. | .textIndex .. | .substring .. =>
        let whole := guardedNumericFact p.code instruction
        if forward && !whole.any NumericFact.check then
          (guardedNumericFact (p.code.take pc) instruction).or whole
        else whole
      | _ => none
    return [row]

/-- The checker and source elaboration use one canonical row table. -/
def checkSourceNumericFacts (tree : Ast.Unit) : Bool :=
  let p := fragment .unit tree
  tree.2.checkCalls && tree.2.checkFutureOwnership && checkNumericFragment p (sourceNumericFacts tree)

/-- Link successful source checking to every reached runtime operand of the
    supported transfers, including cuts around calls and loop back edges. -/
def SourceNumericFactsSoundAussage : Prop :=
  ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
    let p := fragment .unit tree
    NumericFactsAtHeads p (sourceNumericFacts tree)

/-- The checked source rows give bounds once the reachable frame obligations of
    the producer have been discharged. -/
theorem checkedSourceNumericBounds (sound : SourceNumericFactsSoundAussage)
    (tree : Ast.Unit) (checked : checkSourceNumericFacts tree = true) (platform : Plattform) :
    let p := fragment .unit tree
    ∀ (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true →
        ∃ operands, NumericOperands (s.lokal c) b = some operands ∧
          ∀ operand ∈ operands, operand.InBounds := by
  intro p
  have rows : checkNumericFragment p (sourceNumericFacts tree) = true :=
    (Bool.and_eq_true_iff.mp checked).2
  exact internalNumericBounds p (sourceNumericFacts tree) (sound tree checked) rows platform

end Gabbro.Core.Ast.InternalState
