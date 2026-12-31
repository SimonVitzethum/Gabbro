/-!
# Numbers with a floating point

A float is its bits. An operation takes the exact result and rounds it to the nearest float, a tie to the even one, as
IEEE 754 says. Which bits a NaN has that comes out of an operation is not said: `nanBits` is unknown.
-/

namespace Gab'

/-- How many bits are for the exponent and for the fraction. -/
structure Format where
  exponent : Nat
  fraction : Nat

structure Real (f : Format) where
  bits : Nat
deriving DecidableEq

instance {f : Format} : Inhabited (Real f) := ⟨⟨0⟩⟩

@[reducible] def f16 : Format := ⟨5, 10⟩
@[reducible] def f32 : Format := ⟨8, 23⟩
@[reducible] def f64 : Format := ⟨11, 52⟩
@[reducible] def F16 := Real f16
@[reducible] def F32 := Real f32
@[reducible] def F64 := Real f64
@[reducible] def bf16 := Real ⟨8, 7⟩

namespace Real

variable {f : Format}

/-- Exponents are stored with this much more. -/
def bias (f : Format) : Int := 2 ^ (f.exponent - 1) - 1

/-- What the bits stand for: `mantissa * 2 ^ power`, with a sign. -/
inductive Value where
  | nan | infinite (negative : Bool) | finite (negative : Bool) (mantissa : Nat) (power : Int)

def sign (x : Real f) : Bool := x.bits / 2 ^ (f.exponent + f.fraction) % 2 == 1

def value (x : Real f) : Value :=
  let e := x.bits / 2 ^ f.fraction % 2 ^ f.exponent
  let m := x.bits % 2 ^ f.fraction
  if e = 2 ^ f.exponent - 1 then (if m = 0 then .infinite x.sign else .nan)
  else if e = 0 then .finite x.sign m (1 - bias f - f.fraction)
  else .finite x.sign (m + 2 ^ f.fraction) (e - bias f - f.fraction)

def make (negative : Bool) (e m : Nat) : Real f :=
  ⟨(if negative then 2 ^ (f.exponent + f.fraction) else 0) + e * 2 ^ f.fraction + m⟩

def infinity (negative : Bool) : Real f := make negative (2 ^ f.exponent - 1) 0
def zero (negative : Bool) : Real f := make negative 0 0

/-- The sign and the fraction of the NaN that an operation gives; nothing is known of it. -/
opaque nanBits (operation : Nat) (of : List Nat) : Bool × Nat

def nan (operation : Nat) (of : List Nat) : Real f :=
  let b := nanBits operation of
  make b.1 (2 ^ f.exponent - 1) (2 ^ (f.fraction - 1) + b.2 % 2 ^ (f.fraction - 1))

/-- The nearest float to `m * 2 ^ p`, or to a little more than that where `more` says so. -/
def round (negative : Bool) (m : Nat) (p : Int) (more : Bool) : Real f :=
  if m = 0 then zero negative else
  -- The last bit that the result can have stands for `2 ^ q`.
  let least : Int := 1 - bias f - f.fraction
  let q := max least (p + m.log2 - f.fraction)
  let kept : Nat × Nat × Nat :=
    if q ≤ p then (m * 2 ^ (p - q).toNat, 0, 1) else (m / 2 ^ (q - p).toNat, m % 2 ^ (q - p).toNat, 2 ^ (q - p).toNat)
  let up := kept.2.1 * 2 > kept.2.2 || (kept.2.1 * 2 == kept.2.2 && (more || kept.1 % 2 == 1))
  let n := kept.1 + (if up then 1 else 0)
  -- A carry out of the fraction goes on into the exponent.
  let bits := if n < 2 ^ f.fraction then n else (q - least + 1).toNat * 2 ^ f.fraction + (n - 2 ^ f.fraction)
  if bits ≥ (2 ^ f.exponent - 1) * 2 ^ f.fraction then infinity negative
  else ⟨(if negative then 2 ^ (f.exponent + f.fraction) else 0) + bits⟩

/-- The nearest float to `n / d * 2 ^ p`. -/
def quotient (negative : Bool) (n d : Nat) (p : Int) : Real f :=
  let more := f.fraction + 3 + d.log2
  let m := n * 2 ^ more
  -- One more bit at the end for what is left.
  let q := m / d * 2 + (if m % d = 0 then 0 else 1)
  round negative q (p - more - 1) false

def signed (negative : Bool) (m : Nat) : Int := if negative then -(m : Int) else m

def neg (x : Real f) : Real f :=
  let top := 2 ^ (f.exponent + f.fraction)
  if x.sign then ⟨x.bits - top⟩ else ⟨x.bits + top⟩

def add (x y : Real f) : Real f :=
  match x.value, y.value with
  | .nan, _ | _, .nan => nan 0 [x.bits, y.bits]
  | .infinite a, .infinite b => if a = b then x else nan 0 [x.bits, y.bits]
  | .infinite _, _ => x
  | _, .infinite _ => y
  | .finite a m p, .finite b n q =>
    let r := min p q
    let s := signed a (m * 2 ^ (p - r).toNat) + signed b (n * 2 ^ (q - r).toNat)
    if s = 0 then zero (a && b) else round (s < 0) s.natAbs r false

def sub (x y : Real f) : Real f :=
  match y.value with
  | .nan => nan 1 [x.bits, y.bits]
  | _ => add x (neg y)

def mul (x y : Real f) : Real f :=
  match x.value, y.value with
  | .nan, _ | _, .nan => nan 2 [x.bits, y.bits]
  | .infinite a, .infinite b => infinity (a != b)
  | .infinite a, .finite b n _ | .finite b n _, .infinite a => if n = 0 then nan 2 [x.bits, y.bits] else infinity (a != b)
  | .finite a m p, .finite b n q => round (a != b) (m * n) (p + q) false

def div (x y : Real f) : Real f :=
  match x.value, y.value with
  | .nan, _ | _, .nan | .infinite _, .infinite _ => nan 3 [x.bits, y.bits]
  | .infinite a, .finite b _ _ => infinity (a != b)
  | .finite a _ _, .infinite b => zero (a != b)
  | .finite a m p, .finite b n q =>
    if n = 0 then (if m = 0 then nan 3 [x.bits, y.bits] else infinity (a != b))
    else if m = 0 then zero (a != b) else quotient (a != b) m n (p - q)

/-- The largest `r` with `r * r ≤ n`, by halves. -/
def rootFrom (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => let s := r + 2 ^ k; rootFrom n k (if s * s ≤ n then s else r)

def sqrt (x : Real f) : Real f :=
  match x.value with
  | .nan => nan 4 [x.bits]
  | .infinite a => if a then nan 4 [x.bits] else x
  | .finite a m p =>
    if m = 0 then x else if a then nan 4 [x.bits] else
    -- An even power, and enough bits behind it.
    let more := 2 * f.fraction + 6 + (p % 2).toNat
    let n := m * 2 ^ more
    let r := rootFrom n (n.log2 / 2 + 1) 0
    round false (r * 2 + (if r * r = n then 0 else 1)) ((p - more) / 2 - 1) false

/-- `x * y + z`, rounded once. -/
def mulAdd (x y z : Real f) : Real f :=
  match x.value, y.value, z.value with
  | .finite a m p, .finite b n q, .finite c l r =>
    let e := min (p + q) r
    let s := signed (a != b) (m * n * 2 ^ (p + q - e).toNat) + signed c (l * 2 ^ (r - e).toNat)
    if s = 0 then zero ((a != b) && c) else round (s < 0) s.natAbs e false
  | .finite _ _ _, .finite _ _ _, .infinite _ => z
  | .nan, _, _ | _, .nan, _ | _, _, .nan => nan 5 [x.bits, y.bits, z.bits]
  | _, _, _ => add (mul x y) z

/-- `none` where one of them is a NaN; otherwise how `x` stands to `y`. -/
def order (x y : Real f) : Option Ordering :=
  match x.value, y.value with
  | .nan, _ | _, .nan => none
  | .infinite a, .infinite b => some (if a = b then .eq else if a then .lt else .gt)
  | .infinite a, _ => some (if a then .lt else .gt)
  | _, .infinite b => some (if b then .gt else .lt)
  | .finite a m p, .finite b n q =>
    let r := min p q
    some (compare (signed a (m * 2 ^ (p - r).toNat)) (signed b (n * 2 ^ (q - r).toNat)))

instance : Neg (Real f) := ⟨neg⟩
instance : Add (Real f) := ⟨add⟩
instance : Sub (Real f) := ⟨sub⟩
instance : Mul (Real f) := ⟨mul⟩
instance : Div (Real f) := ⟨div⟩
instance : LT (Real f) := ⟨fun x y => order x y = some .lt⟩
instance : LE (Real f) := ⟨fun x y => order x y = some .lt ∨ order x y = some .eq⟩
instance (x y : Real f) : Decidable (x < y) := inferInstanceAs (Decidable (order x y = some .lt))
instance (x y : Real f) : Decidable (x ≤ y) := inferInstanceAs (Decidable (order x y = some .lt ∨ order x y = some .eq))

/-- The nearest float to a whole number. -/
def ofInt (n : Int) : Real f := round (n < 0) n.natAbs 0 false
/-- The nearest float to a number that the text writes, `m * 10 ^ e` or `m / 10 ^ e`. -/
def ofText (m : Nat) (down : Bool) (e : Nat) : Real f :=
  if down then quotient false m (10 ^ e) 0 else round false (m * 10 ^ e) 0 false
instance : OfScientific (Real f) := ⟨ofText⟩
instance (n : Nat) : OfNat (Real f) n := ⟨ofInt n⟩

/-- The same number in another format, rounded if it has no room. -/
def convert {g : Format} (x : Real f) : Real g :=
  match x.value with
  | .nan => nan 6 [x.bits]
  | .infinite a => infinity a
  | .finite a m p => if m = 0 then zero a else round a m p false

/-- The whole number towards zero; a NaN gives 0, and infinities the ends that `low` and `high` say. -/
def toInt (low high : Int) (x : Real f) : Int :=
  match x.value with
  | .nan => 0
  | .infinite a => if a then low else high
  | .finite a m p =>
    let n : Nat := if 0 ≤ p then m * 2 ^ p.toNat else m / 2 ^ (-p).toNat
    max low (min high (signed a n))

end Real

/-- `a == b` for floats: no NaN is equal to anything, and the two zeros are. -/
def same {f : Format} (x y : Real f) : Prop := Real.order x y = some .eq
instance {f : Format} (x y : Real f) : Decidable (same x y) := inferInstanceAs (Decidable (_ = _))

@[reducible] def F16.ofInt (n : Int) : F16 := Real.ofInt n
@[reducible] def F32.ofInt (n : Int) : F32 := Real.ofInt n
@[reducible] def F64.ofInt (n : Int) : F64 := Real.ofInt n
@[reducible] def toF16 {f : Format} (x : Real f) : F16 := x.convert
@[reducible] def toF32 {f : Format} (x : Real f) : F32 := x.convert
@[reducible] def toF64 {f : Format} (x : Real f) : F64 := x.convert

end Gab'
