module

public import Core.Ast.LowLevel.Cell.Meaning
public import Core.Ast.LowLevel.Cell.Value
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- A matrix value: a finite rational, a signed infinity or NaN. The language
    converts in saturating round-to-nearest-even mode, so computed values are
    always finite; infinities and NaN name the bit patterns of the encoding
    and the conversion of an infinite source. -/
inductive MmaWert where
  | endlich (x : Rat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- The unbiased parameters of a binary floating-point matrix format: the
    exponent and mantissa widths, the bias, the largest unbiased exponent of
    a finite value and the largest finite magnitude. -/
structure FloatKenn where
  expBits : Nat
  mantBits : Nat
  bias : Int
  emax : Int
  max : Rat

def kennF16 : FloatKenn := ⟨5, 10, 15, 15, 65504⟩

def kennBf16 : FloatKenn := ⟨8, 7, 127, 127, (255 : Rat) * 2 ^ 120⟩

def kennF8 : FloatKenn :=
  ⟨4, 3, 7, 8, 448⟩

def kennF8e5m2 : FloatKenn := ⟨5, 2, 15, 15, 57344⟩

def kennF4 : FloatKenn := ⟨2, 1, 1, 2, 6⟩

def kennTF32 : FloatKenn := ⟨8, 10, 127, 127, (2047 : Rat) * 2 ^ 117⟩

/-- The accumulator of every floating-point matrix format is `f32`. -/
def kennF32 : FloatKenn := ⟨8, 23, 127, 127, ((2 ^ 24 - 1 : Nat) : Rat) * 2 ^ 104⟩

def kennMax : MmaFormat → Rat
  | .f16 => kennF16.max
  | .bf16 => kennBf16.max
  | .f8 => kennF8.max
  | .i8 => 127
  | .tf32 => kennTF32.max
  | .f8e5m2 => kennF8e5m2.max
  | .f4 => kennF4.max
  | .i4 => 7

/-- Round a rational to the nearest integer, ties to even. The truncated
    quotient and the non-negative remainder decide: below half rounds down,
    above half rounds up, exactly half rounds to the even neighbour. -/
def rundeGanz (x : Rat) : Int :=
  let q := x.num.ediv (x.den : Int)
  let r := x.num.emod (x.den : Int)
  if 2 * r < (x.den : Int) then q
  else if (x.den : Int) < 2 * r then q + 1
  else if q % 2 == 0 then q else q + 1

/-- Halving logarithm with explicit fuel: sixty-four halvings cover every
    magnitude below `2 ^ 64`. Structural in the fuel, so closed values reduce. -/
def natLog2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | fuel + 1, n + 2 => (natLog2Fuel fuel ((n + 2) / 2)) + 1

def natLog2 (n : Nat) : Nat := natLog2Fuel 64 n

/-- The floor of the binary logarithm of a positive rational. The integer
    logarithms of numerator and denominator fix the exponent up to one, and
    the comparison with the exact power decides. -/
def bodenLog2 (a : Rat) : Int :=
  if a <= 0 then 0
  else
    let A := natLog2 a.num.toNat
    let B := natLog2 a.den
    let e0 : Int := (A : Int) - (B : Int)
    if (2 : Rat) ^ e0 <= a then e0 else e0 - 1

/-- Round a rational to the grid of a binary floating-point format,
    round-to-nearest-even. Values above the largest finite magnitude saturate
    to it with the sign kept; zero maps to zero; subnormals use the fixed
    subnormal step with a bump to the smallest normal on overflow; a mantissa
    overflow carries into the next binade; a candidate above the maximum
    saturates. -/
def rundeFloat (kenn : FloatKenn) (x : Rat) : Rat :=
  if x == 0 then 0
  else
    let s : Rat := if x < 0 then -1 else 1
    let a := if x < 0 then -x else x
    if kenn.max < a then s * kenn.max
    else
      let e := bodenLog2 a
      let emin : Int := 1 - kenn.bias
      let cand : Rat :=
        if e < emin then
          let st : Rat := 2 ^ (emin - (kenn.mantBits : Int))
          let q := rundeGanz (a / st)
          if (2 ^ kenn.mantBits : Rat) <= (q : Rat) then 2 ^ emin else (q : Rat) * st
        else
          let st : Rat := 2 ^ (e - (kenn.mantBits : Int))
          let q := rundeGanz (a / st)
          if (2 ^ (kenn.mantBits + 1) : Rat) <= (q : Rat) then 2 ^ (e + 1)
          else (q : Rat) * st
      if kenn.max < cand then s * kenn.max else s * cand

/-- Clamp a rational to an integer interval after round-to-nearest-even:
    the load conversion of the integer matrix formats. -/
def klemmeInt (lo hi : Int) (x : Rat) : Rat :=
  let q := rundeGanz x
  if q < lo then (lo : Rat) else if hi < q then (hi : Rat) else (q : Rat)

/-- Wrap an integer into the signed 32-bit accumulator range. -/
def wickleI32 (z : Int) : Rat :=
  ((((z + 2 ^ 31) % 2 ^ 32) - 2 ^ 31 : Int) : Rat)

/-- The load conversion of every matrix format: round-to-nearest-even with
    saturation to the largest finite magnitude (integers clamp to their
    interval). -/
def rundeFin : MmaFormat → Rat → Rat
  | .i8, x => klemmeInt (-128) 127 x
  | .i4, x => klemmeInt (-8) 7 x
  | .f16, x => rundeFloat kennF16 x
  | .bf16, x => rundeFloat kennBf16 x
  | .f8, x => rundeFloat kennF8 x
  | .tf32, x => rundeFloat kennTF32 x
  | .f8e5m2, x => rundeFloat kennF8e5m2 x
  | .f4, x => rundeFloat kennF4 x

/-- The accumulator conversion of every matrix format: the floating-point
    formats accumulate in `f32`, the integer formats wrap into `i32`. -/
def akkFin : MmaFormat → Rat → Rat
  | .i8, s => wickleI32 (rundeGanz s)
  | .i4, s => wickleI32 (rundeGanz s)
  | .f16, s => rundeFloat kennF32 s
  | .bf16, s => rundeFloat kennF32 s
  | .f8, s => rundeFloat kennF32 s
  | .tf32, s => rundeFloat kennF32 s
  | .f8e5m2, s => rundeFloat kennF32 s
  | .f4, s => rundeFloat kennF32 s

/-- The full conversion of a matrix value: NaN propagates, infinities
    saturate to the largest finite magnitude with the sign kept (the
    saturating mode of the OCP conversion table), finite values round. -/
def rundeW : MmaFormat → MmaWert → MmaWert
  | f, .nan => .nan
  | f, .posInf => .endlich (kennMax f)
  | f, .negInf => .endlich (-(kennMax f))
  | f, .endlich x => .endlich (rundeFin f x)

theorem rundeW_nan (f : MmaFormat) : rundeW f .nan = .nan := by
  cases f <;> rfl

theorem rundeW_posInf (f : MmaFormat) : rundeW f .posInf = .endlich (kennMax f) := by
  cases f <;> rfl

theorem rundeW_negInf (f : MmaFormat) : rundeW f .negInf = .endlich (-(kennMax f)) := by
  cases f <;> rfl

theorem rundeW_endlich (f : MmaFormat) (x : Rat) :
    rundeW f (.endlich x) = .endlich (rundeFin f x) := by
  cases f <;> rfl

/-- The special values of a floating-point encoding: no special patterns,
    the IEEE pattern with infinities, or the E4M3 pattern with a single NaN
    and the remaining top patterns as normals at the largest exponent. -/
inductive FloatArt where
  | reinlich
  | ieee
  | e4m3

/-- One bit field of an interchange pattern: `w` bits at offset `off`. -/
def mmaFeld (p off w : Nat) : Nat := (p / 2 ^ off) % 2 ^ w

/-- Decode one interchange pattern of a floating-point format. Zero patterns
    decode to zero, subnormals to the scaled mantissa, normals to the
    significand times the biased power, the top exponent field to infinities
    and NaN after the format's rule, and every other pattern to its finite
    value. -/
def dekodiereFloat (kenn : FloatKenn) (art : FloatArt) (p : Nat) : MmaWert :=
  let s := mmaFeld p (kenn.expBits + kenn.mantBits) 1
  let e := mmaFeld p kenn.mantBits kenn.expBits
  let m := mmaFeld p 0 kenn.mantBits
  let neg := s == 1
  let vor : Rat := if neg then -1 else 1
  if e == 0 then
    if m == 0 then .endlich 0
    else .endlich (vor * (m : Rat) * 2 ^ ((1 - kenn.bias) - (kenn.mantBits : Int)))
  else if e == 2 ^ kenn.expBits - 1 then
    match art with
    | .reinlich =>
      .endlich (vor * (1 + (m : Rat) / 2 ^ kenn.mantBits) * 2 ^ kenn.emax)
    | .ieee =>
      if m == 0 then (if neg then .negInf else .posInf) else .nan
    | .e4m3 =>
      if m == 2 ^ kenn.mantBits - 1 then .nan
      else .endlich (vor * (1 + (m : Rat) / 2 ^ kenn.mantBits) * 2 ^ kenn.emax)
  else .endlich (vor * (1 + (m : Rat) / 2 ^ kenn.mantBits) * 2 ^ ((e : Int) - kenn.bias))

/-- Decode one interchange pattern of a signed integer format: two's
    complement over the pattern width, wrapped into range. -/
def dekodiereInt (breite : Nat) (p : Nat) : MmaWert :=
  let q := p % 2 ^ breite
  .endlich (if q < 2 ^ (breite - 1) then (q : Rat) else ((q : Int) - 2 ^ breite : Rat))

/-- Decode one interchange pattern of every matrix format. -/
def dekodiere : MmaFormat → Nat → MmaWert
  | .f16, p => dekodiereFloat kennF16 .ieee p
  | .bf16, p => dekodiereFloat kennBf16 .ieee p
  | .f8, p => dekodiereFloat kennF8 .e4m3 p
  | .i8, p => dekodiereInt 8 p
  | .tf32, p => dekodiereFloat kennTF32 .ieee p
  | .f8e5m2, p => dekodiereFloat kennF8e5m2 .ieee p
  | .f4, p => dekodiereFloat kennF4 .reinlich p
  | .i4, p => dekodiereInt 4 p

/-- The exact reduction of one result entry over the loaded format values,
    with the accumulator value as the start. -/
def mmaFormatSum (f : MmaFormat) (A B : List (List Rat)) (Cij : Rat)
    (i j k : Nat) : Rat :=
  match k with
  | 0 => Cij
  | t + 1 => mmaFormatSum f A B Cij i j t +
      rundeFin f (cellAt 0 A i t) * rundeFin f (cellAt 0 B t j)

/-- The format-aware product at `(i, j)`: the exact sum of the loaded
    products, converted once by the accumulator rule of the format. -/
def mmaFormatAt (f : MmaFormat) (A B C : List (List Rat))
    (i j k : Nat) : Rat :=
  akkFin f ((List.range k).foldl
    (fun acc t => acc + rundeFin f (cellAt 0 A i t) * rundeFin f (cellAt 0 B t j))
    (cellAt 0 C i j))

/-- The matrix tile of a format-aware cell over loaded values. -/
def mmaFormatTile (f : MmaFormat) (m n k : Nat)
    (A B C : List (List Rat)) : List (List Rat) :=
  (List.range m).map fun i => (List.range n).map fun j => mmaFormatAt f A B C i j k

/-- The same tile written as the elementwise recurrence, independent of the
    fold the evaluator uses. -/
def mmaFormatSpecTile (f : MmaFormat) (m n k : Nat)
    (A B C : List (List Rat)) : List (List Rat) :=
  (List.range m).map fun i =>
    (List.range n).map fun j => akkFin f (mmaFormatSum f A B (cellAt 0 C i j) i j k)

theorem mmaFormatFold_eq_sum (f : MmaFormat) (A B : List (List Rat))
    (Cij : Rat) (i j k : Nat) :
    (List.range k).foldl
      (fun acc t => acc + rundeFin f (cellAt 0 A i t) * rundeFin f (cellAt 0 B t j))
      Cij =
      mmaFormatSum f A B Cij i j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      rfl

theorem mmaFormatAt_eq_sum (f : MmaFormat) (A B C : List (List Rat))
    (i j k : Nat) :
    mmaFormatAt f A B C i j k =
      akkFin f (mmaFormatSum f A B (cellAt 0 C i j) i j k) := by
  simp only [mmaFormatAt, mmaFormatFold_eq_sum]

theorem mmaFormatTile_eq_specTile (f : MmaFormat) (m n k : Nat)
    (A B C : List (List Rat)) :
    mmaFormatTile f m n k A B C = mmaFormatSpecTile f m n k A B C := by
  unfold mmaFormatTile mmaFormatSpecTile
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  exact mmaFormatAt_eq_sum f A B C i j k

/-- The element format written in a cell tree. Non-matrix forms default to
    `f16`; the default is never used since the tile function only applies to
    the matrix branches. -/
def baumFormat : CellTree form → MmaFormat
  | .mma _ _ _ f _ _ _ _ _ => f
  | .mmaSparse _ _ _ f _ _ _ _ _ => f
  | .intersectBox .. => .f16
  | .intersectTriangle .. => .f16
  | .traverse .. => .f16
  | .reorder .. => .f16
  | .sample .. => .f16
  | .gather .. => .f16

/-- Every format-aware cell is a total function of its checked value slots:
    the dense and sparse matrix forms compute over the loaded format values
    written in the tree, every other form is the ordinary cell. -/
def cellFormatEvaluate {form : CellForm} (tree : CellTree form)
    (s : CellState) : Option CellValue :=
  cellEvalWith (fun m n k A B C => mmaFormatTile (baumFormat tree) m n k A B C) tree s

def cellFormatSpec {form : CellForm} (tree : CellTree form)
    (s : CellState) : Option CellValue :=
  cellEvalWith (fun m n k A B C => mmaFormatSpecTile (baumFormat tree) m n k A B C) tree s

/-- Each format-aware cell computes exactly its declared operation. -/
theorem cellFormatEvaluate_eq_spec {form : CellForm}
    (tree : CellTree form) (s : CellState) :
    cellFormatEvaluate tree s = cellFormatSpec tree s := by
  cases tree <;>
    simp only [cellFormatEvaluate, cellFormatSpec, baumFormat, cellEvalWith,
      mmaFormatTile_eq_specTile]

end Gabbro.Core.Ast.LowLevel
