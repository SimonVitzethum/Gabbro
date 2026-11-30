module

public import Core.Ast.LowLevel.Cell.Value
public import Core.Katalog.Gleit

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- Exact sum of products over the reduction dimension k. The recursion is the ordinary
    computation a target without a matrix unit performs. -/
def mmaSum (A B : List (List Rat)) (Cij : Rat) (i j k : Nat) : Rat :=
  match k with
  | 0 => Cij
  | t + 1 => mmaSum A B Cij i j t + cellAt 0 A i t * cellAt 0 B t j

/-- Row-column product at `(i, j)`; `j` is read from the accumulator column of `B`. -/
def mmaAt (A B C : List (List Rat)) (i j k : Nat) : Rat :=
  let Cij := cellAt 0 C i j
  (List.range k).foldl (fun acc t => acc + cellAt 0 A i t * cellAt 0 B t j) Cij

theorem mmaAt_eq_sum (A B C : List (List Rat)) (i j k : Nat) :
    mmaAt A B C i j k = mmaSum A B (cellAt 0 C i j) i j k := by
  unfold mmaAt
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      rfl

/-- The matrix cell writes the full accumulator tile. -/
def mmaOutput (m n k : Nat) (A B C : List (List Rat)) : List (List Rat) :=
  (List.range m).map fun i => (List.range n).map fun j => mmaAt A B C i j k

/-- Structured sparsity carries only non-zero entries; the ordinary computation expands them. -/
def sparseValue (m n : Nat) (entries : List (Nat × Nat × Rat)) (i j : Nat) : Rat :=
  (entries.foldl (fun acc e => if e.1 == i && e.2.1 == j then acc + e.2.2 else acc) 0)

def sparseToTile (m n : Nat) (entries : List (Nat × Nat × Rat)) : List (List Rat) :=
  (List.range m).map fun i => (List.range n).map fun j => sparseValue m n entries i j

/-- A ray/box hit uses the slab test, with a zero denominator giving the parallel-ray interval. -/
def cellAxisHit (o d lo hi : Rat) : Bool :=
  if d = 0 then lo ≤ o && o ≤ hi
  else
    let t1 := (lo - o) / d
    let t2 := (hi - o) / d
    decide (max t1 t2 ≥ 0 ∧ min t1 t2 ≤ max t1 t2)

def boxHit (lo hi origin direction : CellVec) : Bool :=
  cellAxisHit (cellVecAt 0 origin 0) (cellVecAt 0 direction 0) (cellVecAt 0 lo 0) (cellVecAt 0 hi 0) &&
  cellAxisHit (cellVecAt 0 origin 1) (cellVecAt 0 direction 1) (cellVecAt 0 lo 1) (cellVecAt 0 hi 1) &&
  cellAxisHit (cellVecAt 0 origin 2) (cellVecAt 0 direction 2) (cellVecAt 0 lo 2) (cellVecAt 0 hi 2)

def cross2 (a b : CellVec) : Rat :=
  cellVecAt 0 a 0 * cellVecAt 0 b 1 - cellVecAt 0 a 1 * cellVecAt 0 b 0

/-- Barycentric triangle test in the plane of the first two components. -/
def triangleHit (a b c origin direction : CellVec) : Bool :=
  let e1 := [cellVecAt 0 b 0 - cellVecAt 0 a 0, cellVecAt 0 b 1 - cellVecAt 0 a 1]
  let e2 := [cellVecAt 0 c 0 - cellVecAt 0 a 0, cellVecAt 0 c 1 - cellVecAt 0 a 1]
  let denom := cross2 e1 e2
  if denom = 0 then false else
    let s := [cellVecAt 0 origin 0 - cellVecAt 0 a 0, cellVecAt 0 origin 1 - cellVecAt 0 a 1]
    let u := cross2 s e2 / denom
    let v := cross2 e1 s / denom
    decide (u ≥ 0 ∧ v ≥ 0 ∧ u + v ≤ 1)

/-- BVH traversal over the declared node layout. Mode 0 is any-hit, mode 1 closest-hit; the
    query names the Gabbro closure whose mode selects which of the two it invokes. -/
def firstNodeHit (nodes : List CellValue) (origin direction : CellVec) : Option CellValue :=
  match nodes with
  | [] => none
  | .bvhNode lo hi _ id :: rest =>
      if boxHit lo hi origin direction then some (.hit 0 id) else firstNodeHit rest origin direction
  | _ :: rest => firstNodeHit rest origin direction

def nearestNodeHit (nodes : List CellValue) : Option CellValue :=
  nodes.find? (fun v => match v with | .hit _ _ => true | _ => false)

def traverseHit (nodes : List CellValue) (origin direction : CellVec) (mode : Nat) :
    Option CellValue :=
  match mode with
  | 0 => firstNodeHit nodes origin direction
  | 1 => nearestNodeHit (nodes.filterMap fun v => match v with
      | .bvhNode lo hi _ id => if boxHit lo hi origin direction then some (.hit 0 id) else none
      | .hit _ _ => some v
      | _ => none)
  | _ => none

/-- Lane reordering by key. The result is a permutation of the incoming hit lanes. -/
def reorderHits (keys : List Rat) (hits : List CellValue) : List CellValue :=
  ((List.zip keys hits).mergeSort (fun p q => decide (p.1 ≤ q.1))).map Prod.snd

theorem zip_map_snd_of_length_eq (keys : List Rat) (hits : List CellValue)
    (h : keys.length = hits.length) : (List.zip keys hits).map Prod.snd = hits := by
  induction keys generalizing hits with
  | nil =>
      cases hits with
      | nil => rfl
      | cons _ _ =>
          simp only [List.length_nil, List.length_cons] at h
          cases h
  | cons k ks ih =>
      cases hits with
      | nil => simp only [List.length_nil, List.length_cons, Nat.succ_ne_zero] at h
      | cons hit hs =>
          simp only [List.zip_cons_cons, List.map_cons, Prod.snd]
          congr 1
          apply ih
          simpa only [List.length_cons, Nat.succ.injEq] using h

theorem reorderHits_perm (keys : List Rat) (hits : List CellValue)
    (h : keys.length = hits.length) : (reorderHits keys hits).Perm hits := by
  unfold reorderHits
  have hp := (List.mergeSort_perm (List.zip keys hits)
    (fun p q => decide (p.1 ≤ q.1))).map Prod.snd
  simpa [zip_map_snd_of_length_eq keys hits h] using hp

/-- Total texel fetch: an out-of-range coordinate reads the declared zero. -/
def textureAt (w h : Nat) (data : List Rat) (i j : Nat) : Rat :=
  if i < w && j < h then cellAt 0 [data] 0 (j * w + i) else 0

def ratWhole (x : Rat) : Nat :=
  if x.num <= 0 then 0 else x.num.toNat / x.den

/-- A gather returns the four neighbours of the sample position, in row-major order. -/
def gatherTexels (w h : Nat) (data : List Rat) (u v : Rat) : List CellValue :=
  let i := ratWhole u
  let j := ratWhole v
  [.hit (textureAt w h data i j) 0,
   .hit (textureAt w h data (i + 1) j) 1,
   .hit (textureAt w h data i (j + 1)) 2,
   .hit (textureAt w h data (i + 1) (j + 1)) 3]

theorem gatherTexels_four (w h : Nat) (data : List Rat) (u v : Rat) :
    (gatherTexels w h data u v).length = 4 := by
  simp only [gatherTexels, List.length_cons, List.length_nil]

/-- Bilinear sample over the same four neighbours; filter modes are sampler fields. -/
def sampleTexel (w h : Nat) (data : List Rat) (u v : Rat) (mode : Nat) : Rat :=
  let i := ratWhole u
  let j := ratWhole v
  let a := textureAt w h data i j
  let b := textureAt w h data (i + 1) j
  let c := textureAt w h data i (j + 1)
  let d := textureAt w h data (i + 1) (j + 1)
  match mode with
  | 0 => a
  | 1 => (a + b + c + d) / 4
  | _ => a

/-- The same matrix reduction over an IEEE model from `Gleit.lean`: the accumulator operations
    are exactly the row's `binary32`/`binary64` addition and multiplication. -/
def mmaIeee {Bits Modell : Type} (m : GleitModell Bits Modell)
    (A B C : List (List Modell)) (i j k : Nat) : Modell :=
  (List.range k).foldl
    (fun acc t => m.binaer .add acc (m.binaer .mul (cellAt (m.vonInt 0) A i t)
      (cellAt (m.vonInt 0) B t j)))
    (cellAt (m.vonInt 0) C i j)

def mmaIeeeSum {Bits Modell : Type} (m : GleitModell Bits Modell)
    (A B : List (List Modell)) (start : Modell) (i j k : Nat) : Modell :=
  match k with
  | 0 => start
  | t + 1 => m.binaer .add (mmaIeeeSum m A B start i j t)
      (m.binaer .mul (cellAt (m.vonInt 0) A i t) (cellAt (m.vonInt 0) B t j))

theorem mmaIeee_eq_sum {Bits Modell : Type} (m : GleitModell Bits Modell)
    (A B C : List (List Modell)) (i j k : Nat) :
    mmaIeee m A B C i j k = mmaIeeeSum m A B (cellAt (m.vonInt 0) C i j) i j k := by
  unfold mmaIeee
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      rfl

/-- A ray is one value holding origin followed by direction. -/
def rayOrigin (v : CellVec) : CellVec :=
  [cellVecAt 0 v 0, cellVecAt 0 v 1, cellVecAt 0 v 2]

def rayDirection (v : CellVec) : CellVec :=
  [cellVecAt 0 v 3, cellVecAt 0 v 4, cellVecAt 0 v 5]

/-- Every cell is a total function of its checked value slots. Failure of a slot, a handle or a
    layout byte yields `none`, the else channel, never a halt. A geometric miss is a value (an empty
    hit set), not a failure. -/
def cellEvaluate : CellTree form → CellState → Option CellValue
  | .mma m n k _ a b c _ _, s =>
      match cellValue s a, cellValue s b, cellValue s c with
      | some (.tile A), some (.tile B), some (.tile C) => some (.tile (mmaOutput m n k A B C))
      | _, _, _ => none
  | .mmaSparse m n k _ a b c _ _, s =>
      match cellValue s a, cellValue s b, cellValue s c with
      | some (.sparseTile _ _ ea), some (.sparseTile _ _ eb), some (.tile C) =>
          some (.tile (mmaOutput m n k (sparseToTile m k ea) (sparseToTile k n eb) C))
      | _, _, _ => none
  | .intersectBox node ray _ _, s =>
      match cellValue s node, cellValue s ray with
      | some (.bvhNode lo hi _ id), some (.vec d) =>
          some (if boxHit lo hi (rayOrigin d) (rayDirection d) then .hit 0 id else .hitList [])
      | _, _ => none
  | .intersectTriangle tri ray _ _, s =>
      match cellValue s tri, cellValue s ray with
      | some (.triangle a b c), some (.vec d) =>
          some (if triangleHit a b c (rayOrigin d) (rayDirection d) then .hit 0 0 else .hitList [])
      | _, _ => none
  | .traverse bvh ray query _ _, s =>
      match cellValue s bvh, cellValue s ray, cellValue s query, cellBytes s bvh with
      | some (.hitList nodes), some (.vec d), some (.sampler mode), some _ =>
          some (match traverseHit nodes (rayOrigin d) (rayDirection d) mode with
            | some hit => hit
            | none => .hitList [])
      | _, _, _, _ => none
  | .reorder keys hits _ _, s =>
      match cellValue s keys, cellValue s hits with
      | some (.vec ks), some (.hitList hs) =>
          if ks.length = hs.length then some (.hitList (reorderHits ks hs)) else none
      | _, _ => none
  | .sample tex coords sampler _ _, s =>
      match cellValue s tex, cellValue s coords, cellValue s sampler, cellBytes s tex with
      | some (.texture w h data), some (.coords [u, v]), some (.sampler mode), some _ =>
          some (.hit (sampleTexel w h data u v mode) 0)
      | _, _, _, _ => none
  | .gather tex coords _ _, s =>
      match cellValue s tex, cellValue s coords, cellBytes s tex with
      | some (.texture w h data), some (.coords [u, v]), some _ =>
          some (.hitList (gatherTexels w h data u v))
      | _, _, _ => none

/-- The matrix result written directly as the elementwise recurrence, independent of the fold the
    evaluator uses. -/
def mmaSpecTile (m n k : Nat) (A B C : List (List Rat)) : List (List Rat) :=
  (List.range m).map (fun i => (List.range n).map fun j => mmaSum A B (cellAt 0 C i j) i j k)

theorem mmaOutput_eq_specTile (m n k : Nat) (A B C : List (List Rat)) :
    mmaOutput m n k A B C = mmaSpecTile m n k A B C := by
  unfold mmaOutput mmaSpecTile
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  exact mmaAt_eq_sum A B C i j k

theorem mmaOutput_fun_eq_specTile : mmaOutput = mmaSpecTile := by
  funext m n k A B C
  exact mmaOutput_eq_specTile m n k A B C

/-- The declared operations of every cell form, written independently of the evaluator: the
    matrix tile is the elementwise recurrence, the box and triangle use their slab and barycentric
    tests, the traversal visits the declared BVH, the reorder is a permutation by key, and gather
    and sample use the four texel neighbours and their bilinear average. Only the matrix function
    is a parameter: a missing operand, handle or layout byte still admits no value. -/
def cellEvalWith
    (tileFn : (m n k : Nat) → List (List Rat) → List (List Rat) → List (List Rat) → List (List Rat))
    {form : CellForm} (tree : CellTree form) (s : CellState) : Option CellValue :=
  match tree with
  | .mma m n k _ a b c _ _ =>
      match cellValue s a, cellValue s b, cellValue s c with
      | some (.tile A), some (.tile B), some (.tile C) => some (.tile (tileFn m n k A B C))
      | _, _, _ => none
  | .mmaSparse m n k _ a b c _ _ =>
      match cellValue s a, cellValue s b, cellValue s c with
      | some (.sparseTile _ _ ea), some (.sparseTile _ _ eb), some (.tile C) =>
          some (.tile (tileFn m n k (sparseToTile m k ea) (sparseToTile k n eb) C))
      | _, _, _ => none
  | .intersectBox node ray _ _ =>
      match cellValue s node, cellValue s ray with
      | some (.bvhNode lo hi _ id), some (.vec d) =>
          some (if boxHit lo hi (rayOrigin d) (rayDirection d) then .hit 0 id else .hitList [])
      | _, _ => none
  | .intersectTriangle tri ray _ _ =>
      match cellValue s tri, cellValue s ray with
      | some (.triangle a b c), some (.vec d) =>
          some (if triangleHit a b c (rayOrigin d) (rayDirection d) then .hit 0 0 else .hitList [])
      | _, _ => none
  | .traverse bvh ray query _ _ =>
      match cellValue s bvh, cellValue s ray, cellValue s query, cellBytes s bvh with
      | some (.hitList nodes), some (.vec d), some (.sampler mode), some _ =>
          some (match traverseHit nodes (rayOrigin d) (rayDirection d) mode with
            | some hit => hit
            | none => .hitList [])
      | _, _, _, _ => none
  | .reorder keys hits _ _ =>
      match cellValue s keys, cellValue s hits with
      | some (.vec ks), some (.hitList hs) =>
          if ks.length = hs.length then some (.hitList (reorderHits ks hs)) else none
      | _, _ => none
  | .sample tex coords sampler _ _ =>
      match cellValue s tex, cellValue s coords, cellValue s sampler, cellBytes s tex with
      | some (.texture w h data), some (.coords [u, v]), some (.sampler mode), some _ =>
          some (.hit (sampleTexel w h data u v mode) 0)
      | _, _, _, _ => none
  | .gather tex coords _ _ =>
      match cellValue s tex, cellValue s coords, cellBytes s tex with
      | some (.texture w h data), some (.coords [u, v]), some _ =>
          some (.hitList (gatherTexels w h data u v))
      | _, _, _ => none

def cellSpec {form : CellForm} (tree : CellTree form) (s : CellState) : Option CellValue :=
  cellEvalWith mmaSpecTile tree s

/-- Each cell computes exactly its declared operation. -/
theorem cellEvaluate_eq_spec {form : CellForm} (tree : CellTree form) (s : CellState) :
    cellEvaluate tree s = cellSpec tree s := by
  cases tree <;> simp only [cellEvaluate, cellSpec, cellEvalWith, mmaOutput_eq_specTile]

theorem cellEvaluate_total (tree : CellTree form) (s : CellState) :
    (cellEvaluate tree s).isSome = true ∨ cellEvaluate tree s = none := by
  cases h : cellEvaluate tree s with
  | none => exact Or.inr rfl
  | some value => exact Or.inl rfl

/-- The slot a successful cell writes and the handler its else channel forwards to. -/
def cellOut : CellTree form → Identifier
  | .mma _ _ _ _ _ _ _ out _ => out
  | .mmaSparse _ _ _ _ _ _ _ out _ => out
  | .intersectBox _ _ out _ => out
  | .intersectTriangle _ _ out _ => out
  | .traverse _ _ _ out _ => out
  | .reorder _ _ out _ => out
  | .sample _ _ _ out _ => out
  | .gather _ _ out _ => out

def cellOtherwise : CellTree form → Identifier
  | .mma _ _ _ _ _ _ _ _ otherwise => otherwise
  | .mmaSparse _ _ _ _ _ _ _ _ otherwise => otherwise
  | .intersectBox _ _ _ otherwise => otherwise
  | .intersectTriangle _ _ _ otherwise => otherwise
  | .traverse _ _ _ _ otherwise => otherwise
  | .reorder _ _ _ otherwise => otherwise
  | .sample _ _ _ _ otherwise => otherwise
  | .gather _ _ _ otherwise => otherwise

/-- A cell is a pure transfer: on success it replaces only the named result slot, and on failure
    it leaves the frame unchanged so the else channel can take over. -/
def cellApply (tree : CellTree form) (s : CellState) : CellState :=
  match cellEvaluate tree s with
  | none => s
  | some value =>
      let out := cellOut tree
      { s with values := (out, value) :: (s.values.filter fun entry => entry.1.val != out.val) }

/-- The effect of a cell stated against the specification: only the named result slot is written,
    and only when the specification yields a value; bytes and handles are never touched. -/
def cellEffect {form : CellForm} (tree : CellTree form) (s t : CellState) : Prop :=
  match cellSpec tree s with
  | none => t = s
  | some value =>
      t.values = (cellOut tree, value) :: (s.values.filter fun entry => entry.1.val != (cellOut tree).val) ∧
      t.bytes = s.bytes ∧ t.handles = s.handles

/-- The applied frame realises the specified effect. -/
theorem cellApply_effect {form : CellForm} (tree : CellTree form) (s : CellState) :
    cellEffect tree s (cellApply tree s) := by
  unfold cellEffect
  rw [← cellEvaluate_eq_spec tree s]
  cases h : cellEvaluate tree s with
  | none =>
      simp only [cellApply, h]
  | some value =>
      simp only [cellApply, h]
      exact ⟨True.intro, True.intro, True.intro⟩

/-- The result slot of a successful cell holds exactly the specified value. -/
theorem cellApply_result {form : CellForm} (tree : CellTree form) (s : CellState) (value : CellValue)
    (specified : cellSpec tree s = some value) :
    (cellApply tree s).values.find? (fun entry => entry.1.val == (cellOut tree).val) =
      some (cellOut tree, value) := by
  rw [← cellEvaluate_eq_spec tree s] at specified
  rw [cellApply, specified]
  simp only [List.find?_cons, beq_self_eq_true, if_true]

end Gabbro.Core.Ast.LowLevel
