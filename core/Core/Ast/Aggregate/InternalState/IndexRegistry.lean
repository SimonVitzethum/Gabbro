module

public import Core.Ast.Aggregate.InternalState.DirectExecution
public import Core.Ziel.Korrektheit.PrueferLokal

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog Ziel.Korrektheit

/-- Local source admission for the indexed transfer fragment. The ordinary
    source verdict still checks authority, calls, ownership and flow. -/
def checkIndexedSource (platform : Plattform) (tree : Ast.Unit) : Bool :=
  prueferKombiniert.pruefeLokal platform tree && checkSourceNumericFacts tree

theorem checkIndexedSource_lokal (platform : Plattform) (tree : Ast.Unit)
    (checked : checkIndexedSource platform tree = true) :
    Annahme.Quelle.Lokal ((fragment .unit tree).einheit platform) := by
  have localChecked := (Bool.and_eq_true_iff.mp checked).1
  have localRule := prueferKombiniert_lokalKorrekt platform tree localChecked
  exact ⟨localRule, platform, fragment .unit tree, .quelle platform tree,
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-- The accepted source feeds both the checked rows and the direct rule table.
    The rule equivalence is proved at the original reachable cuts. -/
def indexedSourceUnit (coverage : NumericDirectExecutionAussage)
    (agreement : InternalNumericLoweringAussage) (platform : Plattform)
    (tree : Ast.Unit) (checked : checkIndexedSource platform tree = true) : Semantik.Einheit :=
  lowerNumericUnit coverage agreement tree (Bool.and_eq_true_iff.mp checked).2 platform

theorem indexedSourceUnit_ideal (coverage : NumericDirectExecutionAussage)
    (agreement : InternalNumericLoweringAussage) (platform : Plattform)
    (tree : Ast.Unit) (checked : checkIndexedSource platform tree = true) :
    Annahme.Quelle.Idealbindung (indexedSourceUnit coverage agreement platform tree checked)
      (fragment .unit tree) :=
  ⟨rfl, rfl, rfl, rfl, lowerNumericUnit_ideal coverage agreement tree (Bool.and_eq_true_iff.mp checked).2 platform⟩

theorem checkedIndexedSourceBounds (sound : SourceNumericFactsSoundAussage)
    (platform : Plattform) (tree : Ast.Unit) (checked : checkIndexedSource platform tree = true) :
    let p := fragment .unit tree
    ∀ (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true →
        ∃ operands, NumericOperands (s.lokal c) b = some operands ∧
          ∀ operand ∈ operands, operand.InBounds :=
  checkedSourceNumericBounds sound tree (Bool.and_eq_true_iff.mp checked).2 platform

/-- The checked index rule has an actual parsed array access in each target's
    ideal and implementation source executions. -/
def IndexedSourceErfuellbarAussage : Prop :=
  ∀ (platform : Plattform) (start : AussenStart), ∃ tree : Ast.Unit,
    checkIndexedSource platform tree = true ∧
    Annahme.Quelle.Lokal ((fragment .unit tree).einheit platform) ∧
    CheckedNumericSourceSiteAt platform start (.liesArray 0 (.int 5 5) 1) tree

theorem indexedSource_erfuellbar : IndexedSourceErfuellbarAussage := by
  intro platform start
  let tree := aggregatUnit .arrayIndex
  have site := arrayNumericSourceAt platform start
  have reached := site
  obtain ⟨_, _, _, numeric, _⟩ := reached
  have localChecked : prueferKombiniert.pruefeLokal platform tree = true := by
    change lokalPruefeQuelle tree = true
    rw [lokalPruefeQuelle_eq_of_calls tree rfl rfl]
    rfl
  have checked : checkIndexedSource platform tree = true :=
    Bool.and_eq_true_iff.mpr ⟨localChecked, numeric⟩
  exact ⟨tree, checked, checkIndexedSource_lokal platform tree checked, site⟩

end Gabbro.Core.Ast.InternalState
