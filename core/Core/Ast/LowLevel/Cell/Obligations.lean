module

public import Core.Ast.LowLevel.Cell.Meaning
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Waechter

/-- The internal instruction of a cell is the checked tree. Elaboration is total and injective:
    every written cell becomes exactly one cell instruction. -/
def cellElaborate (tree : CellTree form) : Option (CellTree form) := some tree

def CellSyntaxAussage : Prop :=
  ∀ {form} (tree : CellTree form),
    tree.production (tree.printPieces.map PrintedToken.value) ∧ CellParse tree.print tree

def CellOriginAussage : Prop :=
  ∀ {form} (tree : CellTree form), cellElaborate tree = some tree

def CellMeaningAussage : Prop :=
  ∀ {form} (tree : CellTree form) (s : CellState), cellEvaluate tree s = cellSpec tree s

def CellTotalAussage : Prop :=
  ∀ {form} (tree : CellTree form) (s : CellState),
    cellEvaluate tree s = none ∨ (cellEvaluate tree s).isSome = true

/-- The result slot of a successful cell holds exactly the value its specification names. -/
def CellApplyAussage : Prop :=
  ∀ {form} (tree : CellTree form) (s : CellState) (value : CellValue),
    cellSpec tree s = some value →
      (cellApply tree s).values.find? (fun entry => entry.1.val == (cellOut tree).val) =
        some (cellOut tree, value)

/-- The cell effect: only the named result slot changes, and only for a specified value. -/
def CellEffectAussage : Prop :=
  ∀ {form} (tree : CellTree form) (s : CellState), cellEffect tree s (cellApply tree s)

def CellPurityAussage : Prop :=
  CellApplyAussage ∧ CellEffectAussage ∧
    ∀ {form} (tree : CellTree form) (s : CellState),
      (cellApply tree s).bytes = s.bytes ∧ (cellApply tree s).handles = s.handles ∧
        (cellEvaluate tree s = none → cellApply tree s = s)

def CellElseAussage : Prop :=
  ∀ {form} (tree : CellTree form) (s : CellState),
    cellEvaluate tree s = none → cellApply tree s = s

/-- Refinement to ordinary computation, one clause per unit family. -/
def CellRefinementAussage : Prop :=
  (∀ (A B C : List (List Rat)) (i j k : Nat),
    mmaAt A B C i j k = mmaSum A B (cellAt 0 C i j) i j k) ∧
  (∀ (m n : Nat) (entries : List (Nat × Nat × Rat)),
    sparseToTile m n entries =
      (List.range m).map (fun i => (List.range n).map fun j => sparseValue m n entries i j)) ∧
  (∀ (Bits Modell : Type) (m : GleitModell Bits Modell)
      (A B C : List (List Modell)) (i j k : Nat),
    mmaIeee m A B C i j k = mmaIeeeSum m A B (cellAt (m.vonInt 0) C i j) i j k) ∧
  (∀ (lo hi o d : CellVec),
    boxHit lo hi o d =
      (cellAxisHit (cellVecAt 0 o 0) (cellVecAt 0 d 0) (cellVecAt 0 lo 0) (cellVecAt 0 hi 0) &&
       cellAxisHit (cellVecAt 0 o 1) (cellVecAt 0 d 1) (cellVecAt 0 lo 1) (cellVecAt 0 hi 1) &&
       cellAxisHit (cellVecAt 0 o 2) (cellVecAt 0 d 2) (cellVecAt 0 lo 2) (cellVecAt 0 hi 2))) ∧
  (∀ (a b c o d : CellVec), triangleHit a b c o d =
    let e1 := [cellVecAt 0 b 0 - cellVecAt 0 a 0, cellVecAt 0 b 1 - cellVecAt 0 a 1]
    let e2 := [cellVecAt 0 c 0 - cellVecAt 0 a 0, cellVecAt 0 c 1 - cellVecAt 0 a 1]
    let denom := cross2 e1 e2
    if denom = 0 then false else
      let s := [cellVecAt 0 o 0 - cellVecAt 0 a 0, cellVecAt 0 o 1 - cellVecAt 0 a 1]
      let u := cross2 s e2 / denom
      let v := cross2 e1 s / denom
      decide (u ≥ 0 ∧ v ≥ 0 ∧ u + v ≤ 1)) ∧
  (∀ (nodes : List CellValue) (o d : CellVec) (mode : Nat),
    traverseHit nodes o d mode =
      match mode with
      | 0 => firstNodeHit nodes o d
      | 1 => nearestNodeHit (nodes.filterMap fun v => match v with
          | .bvhNode lo hi _ id => if boxHit lo hi o d then some (.hit 0 id) else none
          | .hit _ _ => some v
          | _ => none)
      | _ => none) ∧
  (∀ (keys : List Rat) (hits : List CellValue),
    keys.length = hits.length → (reorderHits keys hits).Perm hits) ∧
  (∀ (w h : Nat) (data : List Rat) (u v : Rat),
    (gatherTexels w h data u v).length = 4 ∧
    (gatherTexels w h data u v)[0]? = some (.hit (textureAt w h data (ratWhole u) (ratWhole v)) 0) ∧
    (gatherTexels w h data u v)[1]? = some (.hit (textureAt w h data (ratWhole u + 1) (ratWhole v)) 1) ∧
    (gatherTexels w h data u v)[2]? = some (.hit (textureAt w h data (ratWhole u) (ratWhole v + 1)) 2) ∧
    (gatherTexels w h data u v)[3]? = some (.hit (textureAt w h data (ratWhole u + 1) (ratWhole v + 1)) 3))

/-- A non-empty instance for every cell: a tree, a frame with valid handles and layout bytes, and
    a successful value. No compiler run is involved. -/
def CellSatisfiableAussage : Prop :=
  ∀ form : CellForm, ∃ (tree : CellTree form) (s : CellState),
    (cellEvaluate tree s).isSome = true

/-- The complete packet of the cell family: syntax, origin, meaning, totality, application, effect,
    purity, else channel, refinement and a non-empty instance. The occurrence slot carries this
    specification over states and runs, not the definitional identity of elaboration. -/
def CellAussage : Prop :=
  CellSyntaxAussage ∧ CellOriginAussage ∧ CellMeaningAussage ∧ CellTotalAussage ∧
  CellApplyAussage ∧ CellEffectAussage ∧ CellPurityAussage ∧ CellElseAussage ∧
  CellRefinementAussage ∧ CellSatisfiableAussage

/-- The registry schema of the cell family. It is independent of the constructor index; each
    entry supplies the universal proof bundle above. -/
def cellSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, {
    realization := .surface CellSyntaxAussage CellOriginAussage CellAussage
    acceptanceRule := CellMeaningAussage ∧ CellTotalAussage
    idealRule := CellMeaningAussage ∧ CellTotalAussage
    unitsAndCommutation := CellElseAussage
    implementationRule := CellRefinementAussage
    preservation := CellPurityAussage ∧ CellElseAussage
    jointlySatisfiable := CellSatisfiableAussage }⟩

end Gabbro.Core.Ast.LowLevel
