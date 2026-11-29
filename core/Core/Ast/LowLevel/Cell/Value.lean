module

public import Core.Ast.LowLevel.Cell.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- A three-component direction or position in the cell's value model. -/
abbrev CellVec := List Rat

/-- Values a special-unit cell reads and writes. Layouts (BVH nodes, textures, micro-maps) are
    values whose bytes the program built under a declared layout; a cell never invents a handle. -/
inductive CellValue where
  | tile (rows : List (List Rat))
  | sparseTile (m n : Nat) (entries : List (Nat × Nat × Rat))
  | vec (xs : CellVec)
  | bvhNode (lo hi : CellVec) (left right : Nat)
  | triangle (a b c : CellVec)
  | hit (distance : Rat) (id : Nat)
  | hitList (xs : List CellValue)
  | texture (width height : Nat) (data : List Rat)
  | coords (uv : CellVec)
  | sampler (mode : Nat)
  | key (n : Nat)
  | microMap (width height : Nat) (data : List Rat)

/-- The frame state the cells read. Values and layout bytes are reachable only through a valid
    handle; a slot without a handle is the same failure as a missing byte. -/
structure CellState where
  values : List (Identifier × CellValue)
  bytes : List (Identifier × List Rat)
  handles : List Identifier

def cellHandleValid (s : CellState) (name : Identifier) : Bool :=
  s.handles.any (fun handle => handle.val == name.val)

def cellValue (s : CellState) (name : Identifier) : Option CellValue :=
  if cellHandleValid s name then
    (s.values.find? (fun entry => entry.1.val == name.val)).map Prod.snd
  else none

def cellBytes (s : CellState) (name : Identifier) : Option (List Rat) :=
  if cellHandleValid s name then
    (s.bytes.find? (fun entry => entry.1.val == name.val)).map Prod.snd
  else none

/-- Total element access: an out-of-range row or column reads a declared zero. -/
def cellAt {α : Type} (zero : α) (rows : List (List α)) (i j : Nat) : α :=
  (rows.getD i []).getD j zero

def cellVecAt (zero : Rat) (v : CellVec) (i : Nat) : Rat :=
  v.getD i zero

theorem cellAt_eq_getD {α : Type} (zero : α) (rows : List (List α)) (i j : Nat) :
    cellAt zero rows i j = (rows.getD i []).getD j zero := by
  rfl

end Gabbro.Core.Ast.LowLevel
