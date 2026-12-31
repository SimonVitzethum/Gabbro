-- What the language gives without a text of its own: types up to the line `-- Functions`, then functions. What stands here is
-- not asked of the world; a function whose result has `Act ` asks it for a part. How large a value is and how it lies in memory is
-- not here: in Lean `u8` and `u32` are one type, so that is a question.

/-- Memory for `room` values, the first of which are written. -/
structure Prog.«gabbro.core».«unwritten» (T : Type) where
  items : List T
  room : Int
  deriving Inhabited, DecidableEq

@[reducible] def Prog.«gabbro.core».«drain» (T : Type) : Type := List T

/-- An array with several indices: the last one runs first. -/
structure Prog.«gabbro.core».«view» (T : Type) (R : Int) where
  items : List T
  extents : List Int
  deriving Inhabited, DecidableEq

structure Prog.«gabbro.memory».«arena» (T : Type) where
  objects : List T
  deriving Inhabited, DecidableEq

/-- `count` objects from `place` on. -/
structure Prog.«gabbro.memory».«item» (T : Type) where
  place : Int
  count : Int
  deriving Inhabited, DecidableEq

/-- Pages side by side: their bytes, and the number of the first page. -/
structure Prog.«gabbro.core».«pages» where
  bytes : List Int
  number : Int
  deriving Inhabited, DecidableEq

-- Functions
namespace Gab'

/-- A list as a walk of the language: what is left of it, and its first element. -/
def walks (T : Type) : Prog.«gabbro.core».«Walk» (List T) T where
  «left» xs := xs.length
  «next» xs := match xs with
    | [] => (.error {}, [])
    | x :: rest => (.ok x, rest)
/-- A list whose elements go to who walks through it; what is left ends with it. -/
def drains (T : Type) : Prog.«gabbro.core».«Draining» (List T) T where
  «left» xs := xs.length
  «next» xs := match xs with
    | [] => (.error {}, [])
    | x :: rest => (.ok x, rest)
  «end» _ := ()

/-- Which of the items of a view stands at the places `at`: the last extent is the closest one. -/
def placed (extents at' : List Int) : Int := (List.zip extents at').foldl (fun n p => n * p.1 + p.2) 0
/-- The places of a window, in the order of its items. -/
def places : List (Int × Int) → List (List Int)
  | [] => [[]]
  | (a, b) :: more => (List.range (b - a).toNat).flatMap fun (i : Nat) => (places more).map fun p => (a + (i : Int)) :: p

/-- Whether the system has the memory. -/
def room (count : Int) : Act Bool := A.request "memory" count
/-- How many lanes a register of the target has. -/
opaque native : Int

/-- The bit `i` of a number. -/
def bit (x i : Int) : Bool := x / 2 ^ i.toNat % 2 == 1
/-- The number in the bits from `i` on, `n` of them. -/
def bits (x i n : Int) : Int := x / 2 ^ i.toNat % 2 ^ n.toNat
def ofBool (b : Bool) : Int := if b then 1 else 0

/-- What a board has at the place of that name. -/
opaque part {α : Type} [Inhabited α] (what : String) : α
/-- Between numbers and lanes of them there is no such function: no program gets here. -/
opaque target {α β : Type} [Inhabited β] (what : String) (x : α) : β
/-- A function of floats that the hardware or a table comes near to. -/
opaque near {f : Format} (what : String) (x : Real f) : Real f

def Real.clear {f : Format} (x : Real f) : Real f := ⟨x.bits % 2 ^ (f.exponent + f.fraction)⟩
/-- The other one if one is no number; `-0.0` is less than `0.0`. -/
def Real.least {f : Format} (less : Bool) (x y : Real f) : Real f :=
  match Real.order x y with
  | some .lt => if less then x else y
  | some .gt => if less then y else x
  | some .eq => if x.sign == less then x else y
  | none => match x.value, y.value with
    | .nan, .nan => Real.nan 8 [x.bits, y.bits]
    | .nan, _ => y
    | _, _ => x

namespace Scalar
def least (less : Bool) : (s : Scalar) → s.type → s.type → s.type
  | whole _, x, y => if less then min x y else max x y
  | real _, x, y => Real.least less x y
  | lanes s _, x, y => List.zipWith (s.least less) x y
def mulAdd : (s : Scalar) → s.type → s.type → s.type → s.type
  | whole _, x, y, z => x * y + z
  | real _, x, y, z => Real.mulAdd x y z
  | lanes s _, x, y, z => List.zipWith (fun f z => f z) (List.zipWith s.mulAdd x y) z
/-- The nearest value that `t` has. -/
def saturate : (t s : Scalar) → s.type → t.type
  | whole w, whole _, x => Gab'.saturate w x
  | whole w, real _, x => Real.toInt w.least w.most x
  | real _, whole _, x => Real.ofInt x
  | real _, real _, x => Real.convert x
  | lanes t _, lanes s _, x => List.map (saturate t s) x
  | _, _, x => target "saturate" x
def bitsAs : (t s : Scalar) → s.type → t.type
  | whole w, whole v, x => ofBits w (bitsOf v x)
  | whole w, real _, x => ofBits w x.bits
  | real _, whole v, x => ⟨bitsOf v x⟩
  | real _, real _, x => ⟨x.bits⟩
  | _, _, x => target "bits_as" x
end Scalar

namespace Width
def ones (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => n % 2 + ones (n / 2) k
def trailing (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if n % 2 = 1 then 0 else 1 + trailing (n / 2) k
def leading (w : Width) (n : Nat) : Nat := if n = 0 then w.bits else w.bits - 1 - n.log2
/-- The digits of `n` to the base `b`, the last one first in the result. -/
def turned (b n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => turned b (n / b) k (r * b + n % b)
def left (w : Width) (x : Int) (count : Int) : Int :=
  let n := bitsOf w x
  let c := (count % w.bits).toNat
  ofBits w (n * 2 ^ c % 2 ^ w.bits + n / 2 ^ (w.bits - c))
end Width

end Gab'

def Prog.«gabbro.core».«own.free» (T : Type) (_ : T) : Unit := ()
def Prog.«gabbro.core».«own.free_all» (T : Type) (_ : T) : Unit := ()
def Prog.«gabbro.core».«common.new» (T : Type) (value : T) : T := value
def Prog.«gabbro.core».«own.into_common» (T : Type) (self : T) : T := self
def Prog.«gabbro.core».«value.copy» (T : Type) (self : T) : T := self
def Prog.«gabbro.core».«place.replace» (T : Type) (self value : T) : T × T := (self, value)
def Prog.«gabbro.core».«optional.take» (T : Type) (self : Prog.«gabbro.core».«optional» T) : Prog.«gabbro.core».«optional» T × Prog.«gabbro.core».«optional» T := (self, .none)
def Prog.«gabbro.core».«select» (T : Type) (condition : Bool) (yes no : T) : T := if condition then yes else no
def Prog.«gabbro.core».«same_bits» (T : Type) [DecidableEq T] (a b : T) : Bool := decide (a = b)
def Prog.«gabbro.core».«convert» (T _S : Gab'.Width) (x : Int) : Except Prog.«gabbro.core».«Overflow» Int := if T.least ≤ x ∧ x ≤ T.most then .ok x else .error {}
def Prog.«gabbro.core».«wrap» (T _S : Gab'.Width) (x : Int) : Int := Gab'.wrap T x
def Prog.«gabbro.core».«saturate» (T S : Gab'.Scalar) (x : S.type) : T.type := Gab'.Scalar.saturate T S x
def Prog.«gabbro.core».«bits_as» (T S : Gab'.Scalar) (x : S.type) : T.type := Gab'.Scalar.bitsAs T S x
def Prog.«gabbro.core».«precision» (T : Gab'.Format) (_ : Unit) : Int := T.fraction + 1
def Prog.«gabbro.core».«fma» (T : Gab'.Scalar) (a b c : T.type) : T.type := T.mulAdd a b c
def Prog.«gabbro.core».«integer.min» (T : Gab'.Scalar) (self other : T.type) : T.type := T.least true self other
def Prog.«gabbro.core».«integer.max» (T : Gab'.Scalar) (self other : T.type) : T.type := T.least false self other

def Prog.«gabbro.core».«slice.len» (T : Type) (self : List T) : Int := self.len
def Prog.«gabbro.core».«slice.swap» (T : Type) [Inhabited T] (self : List T) (i j : Int) : Unit × List T := ((), Gab'.set (Gab'.set self i (self.getD j.toNat default)) j (self.getD i.toNat default))
def Prog.«gabbro.core».«slice.array» (_N : Int) (T : Type) (self : List T) : (List T × (List T → List T)) × List T := ((self, fun x => x), self)
def Prog.«gabbro.core».«slice.fill» (T : Type) (self : List T) (value : T) : Unit × List T := ((), List.replicate self.length value)
def Prog.«gabbro.core».«slice.copy_from» (T : Type) (_self source : List T) : Unit × List T := ((), source)
def Prog.«gabbro.core».«slice.move_within» (T : Type) (self : List T) (source target count : Int) : Unit × List T := ((), Gab'.setRange self target ((self.drop source.toNat).take count.toNat))

def Prog.«gabbro.core».«unwritten.len» (T : Type) (self : Prog.«gabbro.core».«unwritten» T) : Int := self.room
def Prog.«gabbro.memory».«unwritten.write» (T : Type) (self : Prog.«gabbro.core».«unwritten» T) (index : Int) (value : T) : Unit × Prog.«gabbro.core».«unwritten» T := ((), { self with items := self.items.take index.toNat ++ [value] })
def Prog.«gabbro.memory».«unwritten.append» (_T T : Type) (self : Prog.«gabbro.core».«unwritten» T) (source : List T) : Unit × Prog.«gabbro.core».«unwritten» T := ((), { self with items := self.items ++ source })
def Prog.«gabbro.memory».«unwritten.filled» (T : Type) (self : Prog.«gabbro.core».«unwritten» T) : (List T × (List T → Prog.«gabbro.core».«unwritten» T)) × Prog.«gabbro.core».«unwritten» T := ((self.items, fun x => { self with items := x }), self)
def Prog.«gabbro.memory».«unwritten.take_last» (T : Type) [Inhabited T] (self : Prog.«gabbro.core».«unwritten» T) : T × Prog.«gabbro.core».«unwritten» T := (self.items.getLastD default, { self with items := self.items.dropLast })
def Prog.«gabbro.memory».«unwritten.move_from» (T : Type) (self source : Prog.«gabbro.core».«unwritten» T) : Unit × Prog.«gabbro.core».«unwritten» T × Prog.«gabbro.core».«unwritten» T := ((), { self with items := self.items ++ source.items }, { source with items := [] })
def Prog.«gabbro.memory».«unwritten.forget» (_T T : Type) (self : Prog.«gabbro.core».«unwritten» T) : Unit × Prog.«gabbro.core».«unwritten» T := ((), { self with items := [] })
def Prog.«gabbro.memory».«unwritten.finish» (T : Type) (self : Prog.«gabbro.core».«unwritten» T) : List T := self.items
def Prog.«gabbro.memory».«unwritten.take_all» (T : Type) (self : Prog.«gabbro.core».«unwritten» T) : Prog.«gabbro.core».«drain» T := self.items

def Prog.«gabbro.memory».«allocate» (T : Type) (value : T) : Gab'.Act (Except (Prog.«gabbro.core».«Rejected» T) T) := Gab'.A.bind (Gab'.room 1) fun there => .give (if there then .ok value else .error { «value» := value })
def Prog.«gabbro.memory».«allocate_slice» (T : Type) (count : Int) (zero : T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (List T)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok (List.replicate count.toNat zero) else .error {})
def Prog.«gabbro.memory».«allocate_empty» (T : Type) (count : Int) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (List (Prog.«gabbro.core».«optional» T))) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok (List.replicate count.toNat .none) else .error {})
def Prog.«gabbro.memory».«allocate_unwritten» (T : Type) (count : Int) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.core».«unwritten» T)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok { items := [], room := count } else .error {})
def Prog.«gabbro.memory».«allocate_with» (T : Type) [Inhabited T] [DecidableEq T] (count : Int) (element : Int → T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (List T)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok (List.map (fun i : Nat => element (i : Int)) (List.range count.toNat)) else .error {})
def Prog.«gabbro.memory».«allocate_view» (T : Type) (R : Int) (extents : List Int) (zero : T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.core».«view» T R)) := Gab'.A.bind (Gab'.room (extents.foldl (· * ·) 1)) fun there => .give (if there then .ok { items := List.replicate (extents.foldl (· * ·) 1).toNat zero, extents } else .error {})
def Prog.«gabbro.accelerator».«queue.allocate_slice» (T : Type) (self : Prog.«gabbro.accelerator».«queue») (count : Int) (zero : T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (List T)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok (List.replicate count.toNat zero) else .error {})
def Prog.«gabbro.accelerator».«queue.allocate_view» (T : Type) (R : Int) (self : Prog.«gabbro.accelerator».«queue») (extents : List Int) (zero : T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.core».«view» T R)) := Gab'.A.bind (Gab'.room (extents.foldl (· * ·) 1)) fun there => .give (if there then .ok { items := List.replicate (extents.foldl (· * ·) 1).toNat zero, extents } else .error {})
def Prog.«gabbro.pages».«size» (_ : Unit) : Int := 4096
def Prog.«gabbro.pages».«needed» (bytes : Int) : Int := (bytes + 4095) / 4096
def Prog.«gabbro.pages».«allocate» (count : Int) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» Prog.«gabbro.core».«pages») := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok { bytes := List.replicate (count * 4096).toNat 0, number := 0 } else .error {})
def Prog.«gabbro.pages».«allocate_unwritten» (count : Int) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.core».«unwritten» Prog.«gabbro.core».«pages»)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok { items := [], room := count } else .error {})
def Prog.«gabbro.pages».«allocate_slice» (T : Type) (count : Int) (zero : T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (List T)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok (List.replicate count.toNat zero) else .error {})
def Prog.«gabbro.pages».«allocate_at» (count : Int) (_where : Prog.«gabbro.pages».«Placement») : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» Prog.«gabbro.core».«pages») := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok { bytes := List.replicate (count * 4096).toNat 0, number := 0 } else .error {})
def Prog.«gabbro.pages».«allocate_value» (T : Type) (zero : T) (_ : Unit) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» T) := Gab'.A.bind (Gab'.room 1) fun there => .give (if there then .ok zero else .error {})
def Prog.«gabbro.pages».«allocate_with» (T : Type) [Inhabited T] [DecidableEq T] (count : Int) (element : Int → T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (List T)) := Gab'.A.bind (Gab'.room count) fun there => .give (if there then .ok (List.map (fun i : Nat => element (i : Int)) (List.range count.toNat)) else .error {})
def Prog.«gabbro.pages».«join» (a b : Prog.«gabbro.core».«pages») : Except (Prog.«gabbro.core».«Apart» Prog.«gabbro.core».«pages») Prog.«gabbro.core».«pages» := if b.number == a.number + (a.bytes.length : Int) / 4096 then .ok { bytes := a.bytes ++ b.bytes, number := a.number } else .error { «left» := a, «right» := b }
def Prog.«gabbro.pages».«pages.count» (self : Prog.«gabbro.core».«pages») : Int := (self.bytes.length : Int) / 4096
def Prog.«gabbro.pages».«unwritten.count» (T : Type) [Inhabited T] [DecidableEq T] (self : Prog.«gabbro.core».«unwritten» T) : Int := self.room
def Prog.«gabbro.pages».«pages.number» (self : Prog.«gabbro.core».«pages») : Int := self.number
def Prog.«gabbro.pages».«pages.len» (self : Prog.«gabbro.core».«pages») : Int := (self.bytes.length : Int)
def Prog.«gabbro.pages».«pages.bytes» (self : Prog.«gabbro.core».«pages») : ((List Int × (List Int → Prog.«gabbro.core».«pages»)) × Prog.«gabbro.core».«pages») := ((self.bytes, fun bs => { self with bytes := bs }), self)
def Prog.«gabbro.pages».«pages.write» (self : Prog.«gabbro.core».«pages») (offset : Int) (bytes : List Int) : Unit × Prog.«gabbro.core».«pages» := ((), { self with bytes := Gab'.setRange self.bytes offset bytes })
def Prog.«gabbro.pages».«pages.split» (self : Prog.«gabbro.core».«pages») (count : Int) : Prog.«gabbro.core».«pages» × Prog.«gabbro.core».«pages» := ({ self with bytes := self.bytes.take (count * 4096).toNat }, { bytes := self.bytes.drop (count * 4096).toNat, number := self.number + count })
def Prog.«gabbro.pages».«common.len» (T : Type) [Inhabited T] [DecidableEq T] (self : Prog.«gabbro.core».«pages») : Int := (self.bytes.length : Int)
def Prog.«gabbro.pages».«common.read» (T : Type) [Inhabited T] [DecidableEq T] (self : Prog.«gabbro.core».«pages») (offset : Int) (target : List Int) : Unit × List Int := ((), (self.bytes.drop offset.toNat).take target.length)
@[reducible] def Prog.«gabbro.core».«view».«set'extents» {T : Type} {R : Int} (r : Prog.«gabbro.core».«view» T R) (v : List Int) : Prog.«gabbro.core».«view» T R := { r with extents := v }
def Prog.«gabbro.core».«view».«in'» {T : Type} [Inhabited T] {R : Int} (v : Prog.«gabbro.core».«view» T R) (i : List Int) : T := v.items[Gab'.placed v.extents i]!
def Prog.«gabbro.core».«view».«set'in» {T : Type} [Inhabited T] {R : Int} (v : Prog.«gabbro.core».«view» T R) (i : List Int) (x : T) : Prog.«gabbro.core».«view» T R := { v with items := Gab'.set v.items (Gab'.placed v.extents i) x }
def Prog.«gabbro.core».«view».«window'» {T : Type} [Inhabited T] {R : Int} (v : Prog.«gabbro.core».«view» T R) (w : List (Int × Int)) : Prog.«gabbro.core».«view» T R := { items := (Gab'.places w).map v.in', extents := w.map fun p => p.2 - p.1 }
def Prog.«gabbro.core».«view».«set'window» {T : Type} [Inhabited T] {R : Int} (v : Prog.«gabbro.core».«view» T R) (w : List (Int × Int)) (x : Prog.«gabbro.core».«view» T R) : Prog.«gabbro.core».«view» T R := (List.zip (Gab'.places w) x.items).foldl (fun v p => v.set'in p.1 p.2) v
def Prog.«gabbro.memory».«prefetch» (T : Type) (_ : T) (_ : Prog.«gabbro.memory».«AccessKind») : Unit := ()
def Prog.«gabbro.memory».«demote» (T : Type) (_ : T) : Unit := ()
def Prog.«gabbro.memory».«write_past» (T : Type) (xs : List T) : Unit × List T := ((), xs)

def Prog.«gabbro.memory».«allocate_arena» (T : Type) (capacity : Int) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.memory».«arena» T)) := Gab'.A.bind (Gab'.room capacity) fun there => .give (if there then .ok { objects := [] } else .error {})
def Prog.«gabbro.memory».«arena.len» (T : Type) (self : Prog.«gabbro.memory».«arena» T) : Int := self.objects.len
def Prog.«gabbro.memory».«arena.add» (T : Type) (self : Prog.«gabbro.memory».«arena» T) (value : T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.memory».«item» Unit) × Prog.«gabbro.memory».«arena» T) := Gab'.A.bind (Gab'.room 1) fun there => .give (if there then (.ok { place := self.objects.len, count := 1 }, { objects := self.objects ++ [value] }) else (.error {}, self))
def Prog.«gabbro.memory».«arena.add_all» (T : Type) (self : Prog.«gabbro.memory».«arena» T) (values : List T) : Gab'.Act (Except Prog.«gabbro.core».«OutOfMemory» (Prog.«gabbro.memory».«item» Unit) × Prog.«gabbro.memory».«arena» T) := Gab'.A.bind (Gab'.room values.len) fun there => .give (if there then (.ok { place := self.objects.len, count := values.len }, { objects := self.objects ++ values }) else (.error {}, self))
def Prog.«gabbro.memory».«arena.get» (T : Type) [Inhabited T] (self : Prog.«gabbro.memory».«arena» T) (i : Prog.«gabbro.memory».«item» Unit) : Except Prog.«gabbro.core».«Outside» (T × (T → Prog.«gabbro.memory».«arena» T)) × Prog.«gabbro.memory».«arena» T := (if i.place < self.objects.len then .ok (self.objects.getD i.place.toNat default, fun x => { objects := Gab'.set self.objects i.place x }) else .error {}, self)
def Prog.«gabbro.memory».«arena.get_all» (T : Type) (self : Prog.«gabbro.memory».«arena» T) (i : Prog.«gabbro.memory».«item» Unit) : Except Prog.«gabbro.core».«Outside» (List T × (List T → Prog.«gabbro.memory».«arena» T)) × Prog.«gabbro.memory».«arena» T := (if i.place + i.count ≤ self.objects.len then .ok ((self.objects.drop i.place.toNat).take i.count.toNat, fun x => { objects := Gab'.setRange self.objects i.place x }) else .error {}, self)
def Prog.«gabbro.memory».«arena.objects» (T : Type) (self : Prog.«gabbro.memory».«arena» T) : (List T × (List T → Prog.«gabbro.memory».«arena» T)) × Prog.«gabbro.memory».«arena» T := ((self.objects, fun x => { objects := x }), self)
def Prog.«gabbro.memory».«arena.reset» (T : Type) (_self : Prog.«gabbro.memory».«arena» T) : Unit × Prog.«gabbro.memory».«arena» T := ((), { objects := [] })
def Prog.«gabbro.memory».«arena.index» (T : Type) (_self : Prog.«gabbro.memory».«arena» T) (i : Prog.«gabbro.memory».«item» Unit) : Int := i.place

def Prog.«gabbro.bits».«largest» (T : Gab'.Width) (_ : Unit) : Int := T.most
def Prog.«gabbro.bits».«smallest» (T : Gab'.Width) (_ : Unit) : Int := T.least
def Prog.«gabbro.bits».«width» (T : Gab'.Width) (_ : Unit) : Int := T.bits
def Prog.«gabbro.bits».«count_ones» (T : Gab'.Width) (x : Int) : Int := Gab'.Width.ones (Gab'.bitsOf T x) T.bits
def Prog.«gabbro.bits».«leading_zeros» (T : Gab'.Width) (x : Int) : Int := T.leading (Gab'.bitsOf T x)
def Prog.«gabbro.bits».«trailing_zeros» (T : Gab'.Width) (x : Int) : Int := Gab'.Width.trailing (Gab'.bitsOf T x) T.bits
def Prog.«gabbro.bits».«is_power_of_two» (T : Gab'.Width) (x : Int) : Bool := Gab'.Width.ones (Gab'.bitsOf T x) T.bits == 1
def Prog.«gabbro.bits».«rotate_left» (T : Gab'.Width) (x count : Int) : Int := T.left x count
def Prog.«gabbro.bits».«rotate_right» (T : Gab'.Width) (x count : Int) : Int := T.left x (-count)
def Prog.«gabbro.bits».«choose» (T : Gab'.Width) (m a b : Int) : Int := Gab'.or T (Gab'.and T m a) (Gab'.and T (Gab'.not T m) b)
def Prog.«gabbro.bits».«reverse_bits» (T : Gab'.Width) (x : Int) : Int := Gab'.ofBits T (Gab'.Width.turned 2 (Gab'.bitsOf T x) T.bits 0)
def Prog.«gabbro.bits».«reverse_bytes» (T : Gab'.Width) (x : Int) : Int := Gab'.ofBits T (Gab'.Width.turned 256 (Gab'.bitsOf T x) (T.bits / 8) 0)
def Prog.«gabbro.bits».«extract» (T : Gab'.Width) (x low count : Int) : Int := Gab'.ofBits T (Gab'.bitsOf T x / 2 ^ low.toNat % 2 ^ count.toNat)
def Prog.«gabbro.bits».«multiply_wide» (T : Gab'.Width) (a b : Int) : Int × Int := (Gab'.wrap T (a * b), (a * b) / 2 ^ T.bits)
def Prog.«gabbro.bits».«divide_wide» (T : Gab'.Width) (high low by' : Int) : Int × Int := ((high * 2 ^ T.bits + low) / by', (high * 2 ^ T.bits + low) % by')

def Prog.«gabbro.math».«sqrt» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := x.sqrt
def Prog.«gabbro.math».«abs» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := x.clear
def Prog.«gabbro.math».«copy_sign» (T : Gab'.Format) (x sign : Gab'.Real T) : Gab'.Real T := if sign.sign then x.clear.neg else x.clear
def Prog.«gabbro.math».«sin» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "sin" x
def Prog.«gabbro.math».«cos» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "cos" x
def Prog.«gabbro.math».«tan» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "tan" x
def Prog.«gabbro.math».«arc_sine» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "arc_sine" x
def Prog.«gabbro.math».«arc_cosine» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "arc_cosine" x
def Prog.«gabbro.math».«tanh» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "tanh" x
def Prog.«gabbro.math».«exp» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "exp" x
def Prog.«gabbro.math».«exp2» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "exp2" x
def Prog.«gabbro.math».«log» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "log" x
def Prog.«gabbro.math».«log2» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "log2" x
def Prog.«gabbro.math».«exp_less_one» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "exp_less_one" x
def Prog.«gabbro.math».«log_one_plus» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "log_one_plus" x
def Prog.«gabbro.math».«log10» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "log10" x
def Prog.«gabbro.math».«error_function» (T : Gab'.Format) (x : Gab'.Real T) : Gab'.Real T := Gab'.near "error_function" x
def Prog.«gabbro.core».«Field.of» (S : Type) (_T : Type) {I : Type → Type u} (self : Gab'.FieldOf I S) (value : S) : (self.T × (self.T → S)) × S :=
  ((self.get value, self.put value), value)
