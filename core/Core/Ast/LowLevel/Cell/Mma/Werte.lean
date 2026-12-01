module

public import Core.Ast.LowLevel.Cell.Meaning
public import Core.Ast.LowLevel.Cell.Value
public import Core.Katalog.Rows.Form
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Monoid.NatCast
public import Mathlib.Algebra.Order.ZeroLEOne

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

/-- A dyadic rational: the value `mant / 2 ^ e2`. Every matrix value is
    dyadic, so decoding, loading and accumulation are exact integer
    arithmetic with no normalization. -/
structure Dyadisch where
  mant : Int
  e2 : Nat
  deriving DecidableEq, Repr

/-- Semantic equality of dyadics by cross-multiplication. -/
def dyadischGleich (a b : Dyadisch) : Bool :=
  a.mant * (2 ^ b.e2 : Int) == b.mant * (2 ^ a.e2 : Int)

theorem dyadischGleich_wahr (a b : Dyadisch) :
    dyadischGleich a b = true ↔ a.mant * (2 ^ b.e2 : Int) = b.mant * (2 ^ a.e2 : Int) := by
  simp only [dyadischGleich, beq_iff_eq]

/-- The rational meaning of a dyadic value. -/
def dyadischWert (d : Dyadisch) : Rat :=
  (d.mant : Rat) / 2 ^ d.e2

/-- Equal dyadics mean equal rationals. -/
theorem dyadischGleich_wert {a b : Dyadisch} (h : dyadischGleich a b = true) :
    dyadischWert a = dyadischWert b := by
  have heq : a.mant * (2 ^ b.e2 : Int) = b.mant * (2 ^ a.e2 : Int) :=
    (dyadischGleich_wahr a b).mp h
  have hcast : (a.mant : Rat) * (2 : Rat) ^ b.e2
      = (b.mant : Rat) * (2 : Rat) ^ a.e2 := by
    exact_mod_cast heq
  have h2a : (2 : Rat) ^ a.e2 ≠ 0 :=
    pow_ne_zero (M₀ := Rat) (n := a.e2) (show (2 : Rat) ≠ 0 from two_ne_zero)
  have h2b : (2 : Rat) ^ b.e2 ≠ 0 :=
    pow_ne_zero (M₀ := Rat) (n := b.e2) (show (2 : Rat) ≠ 0 from two_ne_zero)
  simp only [dyadischWert]
  rw [div_eq_div_iff h2a h2b]
  exact hcast

/-- The unbiased parameters of a binary floating-point matrix format: the
    exponent and mantissa widths, the bias, the largest unbiased exponent of
    a finite value and the largest finite magnitude as an integer. -/
structure FloatKenn where
  expBits : Nat
  mantBits : Nat
  bias : Int
  emax : Int
  maxMant : Int

def kennF16 : FloatKenn := ⟨5, 10, 15, 15, 65504⟩

def kennBf16 : FloatKenn := ⟨8, 7, 127, 127, (255 : Int) * 2 ^ 120⟩

def kennF8 : FloatKenn :=
  ⟨4, 3, 7, 8, 448⟩

def kennF8e5m2 : FloatKenn := ⟨5, 2, 15, 15, 57344⟩

def kennF4 : FloatKenn := ⟨2, 1, 1, 2, 6⟩

def kennTF32 : FloatKenn := ⟨8, 10, 127, 127, (2047 : Int) * 2 ^ 117⟩

/-- The accumulator of every floating-point matrix format is `f32`. -/
def kennF32 : FloatKenn := ⟨8, 23, 127, 127, ((2 ^ 24 - 1 : Nat) : Int) * 2 ^ 104⟩

def formatMaxMant : MmaFormat → Int
  | .f16 => kennF16.maxMant
  | .bf16 => kennBf16.maxMant
  | .f8 => kennF8.maxMant
  | .i8 => 127
  | .tf32 => kennTF32.maxMant
  | .f8e5m2 => kennF8e5m2.maxMant
  | .f4 => kennF4.maxMant
  | .i4 => 7

def kennMax : MmaFormat → Rat
  | f => ((formatMaxMant f : Int) : Rat)

/-- Round an explicit numerator and positive denominator to the nearest
    integer, ties to even. The truncated quotient and the non-negative
    remainder decide: below half rounds down, above half rounds up, exactly
    half rounds to the even neighbour. -/
def rundeGanzZahl (n : Int) (d : Nat) : Int :=
  let q := n.ediv (d : Int)
  let r := n.emod (d : Int)
  if 2 * r < (d : Int) then q
  else if (d : Int) < 2 * r then q + 1
  else if q % 2 == 0 then q else q + 1

/-- Round a rational to the nearest integer, ties to even. -/
def rundeGanz (x : Rat) : Int :=
  rundeGanzZahl x.num x.den

/-- Halving logarithm with explicit fuel: sixty-four halvings cover every
    magnitude below `2 ^ 64`. Structural in the fuel, so closed values reduce. -/
def natLog2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | fuel + 1, n + 2 => (natLog2Fuel fuel ((n + 2) / 2)) + 1

def natLog2 (n : Nat) : Nat := natLog2Fuel 64 n

/-- The floor of the binary logarithm of a positive rational given as
    numerator and denominator. The integer logarithms fix the exponent up to
    one, and the comparison with the exact power decides. -/
def bodenLog2Nat (a d : Nat) : Int :=
  if d == 0 then 0
  else
    let A := natLog2 a
    let B := natLog2 d
    let e0 : Int := (A : Int) - (B : Int)
    let ok : Bool :=
      if 0 ≤ e0 then (2 ^ e0.toNat) * d ≤ a
      else d ≤ a * 2 ^ (-e0).toNat
    if ok then e0 else e0 - 1

/-- Two to an integer power as a dyadic value. -/
def dyadischZweiPotenz (k : Int) : Dyadisch :=
  if 0 ≤ k then ⟨2 ^ k.toNat, 0⟩ else ⟨1, (-k).toNat⟩

/-- Round an explicit numerator and denominator to the grid of a binary
    floating-point format, round-to-nearest-even. Values above the largest
    finite magnitude saturate to it; zero maps to zero; subnormals use the
    fixed subnormal step with a bump to the smallest normal on overflow; a
    mantissa overflow carries into the next binade; a candidate above the
    maximum saturates. -/
def rundeDyadisch (kenn : FloatKenn) (n : Int) (d : Nat) : Dyadisch :=
  if n == 0 then ⟨0, 0⟩
  else
    let s : Int := if n < 0 then -1 else 1
    let a := n.natAbs
    if kenn.maxMant * (d : Int) < (a : Int) then ⟨s * kenn.maxMant, 0⟩
    else
      let e := bodenLog2Nat a d
      let emin : Int := 1 - kenn.bias
      let cand : Dyadisch :=
        if e < emin then
          let subExp : Nat := kenn.mantBits + kenn.bias.toNat - 1
          let q := rundeGanzZahl ((a : Int) * 2 ^ subExp) d
          if (2 ^ kenn.mantBits : Int) ≤ q then dyadischZweiPotenz emin
          else ⟨q, subExp⟩
        else
          let mInt : Int := (kenn.mantBits : Int)
          let q :=
            if mInt ≤ e then rundeGanzZahl (a : Int) (d * 2 ^ (e - mInt).toNat)
            else rundeGanzZahl ((a : Int) * 2 ^ (mInt - e).toNat) d
          if (2 ^ (kenn.mantBits + 1) : Int) ≤ q then dyadischZweiPotenz (e + 1)
          else if mInt ≤ e then ⟨q * 2 ^ (e - mInt).toNat, 0⟩
          else ⟨q, (mInt - e).toNat⟩
      if kenn.maxMant * (2 ^ cand.e2 : Int) < cand.mant then ⟨s * kenn.maxMant, 0⟩
      else ⟨s * cand.mant, cand.e2⟩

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
  | .f16, x => dyadischWert (rundeDyadisch kennF16 x.num x.den)
  | .bf16, x => dyadischWert (rundeDyadisch kennBf16 x.num x.den)
  | .f8, x => dyadischWert (rundeDyadisch kennF8 x.num x.den)
  | .tf32, x => dyadischWert (rundeDyadisch kennTF32 x.num x.den)
  | .f8e5m2, x => dyadischWert (rundeDyadisch kennF8e5m2 x.num x.den)
  | .f4, x => dyadischWert (rundeDyadisch kennF4 x.num x.den)

/-- The accumulator conversion of every matrix format: the floating-point
    formats accumulate in `f32`, the integer formats wrap into `i32`. -/
def akkFin : MmaFormat → Rat → Rat
  | .i8, s => wickleI32 (rundeGanz s)
  | .i4, s => wickleI32 (rundeGanz s)
  | .f16, s => dyadischWert (rundeDyadisch kennF32 s.num s.den)
  | .bf16, s => dyadischWert (rundeDyadisch kennF32 s.num s.den)
  | .f8, s => dyadischWert (rundeDyadisch kennF32 s.num s.den)
  | .tf32, s => dyadischWert (rundeDyadisch kennF32 s.num s.den)
  | .f8e5m2, s => dyadischWert (rundeDyadisch kennF32 s.num s.den)
  | .f4, s => dyadischWert (rundeDyadisch kennF32 s.num s.den)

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

/-- A decoded interchange pattern: a dyadic finite value, an infinity or NaN. -/
inductive MmaBit where
  | endlich (d : Dyadisch)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- The matrix meaning of a decoded pattern. -/
def bitWert : MmaBit → MmaWert
  | .endlich d => .endlich (dyadischWert d)
  | .posInf => .posInf
  | .negInf => .negInf
  | .nan => .nan

/-- The dyadic finite value of a decoded pattern, if any. -/
def bitDyadisch : MmaBit → Dyadisch
  | .endlich d => d
  | _ => ⟨0, 0⟩

/-- The finite normal value of `vor * (2 ^ m + m) * 2 ^ (e - bias)` as a
    dyadic pair. -/
def normalDyadisch (kenn : FloatKenn) (vor : Int) (e m : Nat) : Dyadisch :=
  let num : Int := vor * ((2 ^ kenn.mantBits : Int) + (m : Int))
  let rest : Int := (e : Int) - kenn.bias - (kenn.mantBits : Int)
  if 0 ≤ rest then ⟨num * 2 ^ rest.toNat, 0⟩ else ⟨num, (-rest).toNat⟩

/-- Decode one interchange pattern of a floating-point format. Zero patterns
    decode to zero, subnormals to the scaled mantissa, normals to the
    significand times the biased power, the top exponent field to infinities
    and NaN after the format's rule, and every other pattern to its finite
    value. -/
def dekodiereDyadischFloat (kenn : FloatKenn) (art : FloatArt) (p : Nat) : MmaBit :=
  let s := mmaFeld p (kenn.expBits + kenn.mantBits) 1
  let e := mmaFeld p kenn.mantBits kenn.expBits
  let m := mmaFeld p 0 kenn.mantBits
  let vor : Int := if s == 1 then -1 else 1
  if e == 0 then
    if m == 0 then .endlich ⟨0, 0⟩
    else .endlich ⟨vor * (m : Int), kenn.mantBits + kenn.bias.toNat - 1⟩
  else if e == 2 ^ kenn.expBits - 1 then
    match art with
    | .reinlich => .endlich (normalDyadisch kenn vor e m)
    | .ieee =>
      if m == 0 then (if s == 1 then .negInf else .posInf) else .nan
    | .e4m3 =>
      if m == 2 ^ kenn.mantBits - 1 then .nan
      else .endlich (normalDyadisch kenn vor e m)
  else .endlich (normalDyadisch kenn vor e m)

/-- Decode one interchange pattern of a signed integer format: two's
    complement over the pattern width, wrapped into range. -/
def dekodiereDyadischInt (breite : Nat) (p : Nat) : MmaBit :=
  let q := p % 2 ^ breite
  .endlich ⟨if q < 2 ^ (breite - 1) then (q : Int) else (q : Int) - 2 ^ breite, 0⟩

/-- Decode one interchange pattern of every matrix format. -/
def dekodiereDyadisch : MmaFormat → Nat → MmaBit
  | .f16, p => dekodiereDyadischFloat kennF16 .ieee p
  | .bf16, p => dekodiereDyadischFloat kennBf16 .ieee p
  | .f8, p => dekodiereDyadischFloat kennF8 .e4m3 p
  | .i8, p => dekodiereDyadischInt 8 p
  | .tf32, p => dekodiereDyadischFloat kennTF32 .ieee p
  | .f8e5m2, p => dekodiereDyadischFloat kennF8e5m2 .ieee p
  | .f4, p => dekodiereDyadischFloat kennF4 .reinlich p
  | .i4, p => dekodiereDyadischInt 4 p

/-- Decode one interchange pattern of every matrix format. -/
def dekodiere : MmaFormat → Nat → MmaWert
  | f, p => bitWert (dekodiereDyadisch f p)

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
