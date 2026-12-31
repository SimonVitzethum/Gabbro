import Base
import Floats

namespace Gab'

/-- Which numbers a parameter for numbers of any kind stands for: whole ones, floats, or lanes of them. -/
inductive Scalar where
  | whole (w : Width)
  | real (f : Format)
  | lanes (of : Scalar) (many : Int)

namespace Scalar

@[reducible] def type : Scalar → Type
  | whole _ => Int
  | real f => Real f
  | lanes s _ => List s.type

instance : (s : Scalar) → Inhabited s.type
  | whole _ => ⟨0⟩
  | real _ => ⟨⟨0⟩⟩
  | lanes _ _ => ⟨[]⟩
instance decided : (s : Scalar) → DecidableEq s.type
  | whole _ => inferInstanceAs (DecidableEq Int)
  | real f => inferInstanceAs (DecidableEq (Real f))
  | lanes s _ => have := decided s; inferInstanceAs (DecidableEq (List s.type))

def number : (s : Scalar) → Int → s.type
  | whole _, n => n
  | real _, n => Real.ofInt n
  | lanes s many, n => List.replicate many.toNat (s.number n)
def add : (s : Scalar) → s.type → s.type → s.type
  | whole _, x, y => x + y
  | real _, x, y => Real.add x y
  | lanes s _, x, y => List.zipWith s.add x y
def sub : (s : Scalar) → s.type → s.type → s.type
  | whole _, x, y => x - y
  | real _, x, y => Real.sub x y
  | lanes s _, x, y => List.zipWith s.sub x y
def mul : (s : Scalar) → s.type → s.type → s.type
  | whole _, x, y => x * y
  | real _, x, y => Real.mul x y
  | lanes s _, x, y => List.zipWith s.mul x y
def div : (s : Scalar) → s.type → s.type → s.type
  | whole _, x, y => Int.tdiv x y
  | real _, x, y => Real.div x y
  | lanes s _, x, y => List.zipWith s.div x y
/-- Lanes have no order as a whole: comparing them is a mask, not a claim. -/
def order : (s : Scalar) → s.type → s.type → Option Ordering
  | whole _, x, y => some (compare x y)
  | real _, x, y => Real.order x y
  | lanes _ _, _, _ => none

end Scalar

/-- What a function that is declared takes and what it gives, for a parameter that stands for any function. -/
structure Signature where
  arguments : Type
  result : Type
  /-- The result or the error. -/
  whole : Type
  [some_arguments : Inhabited arguments]
  [same_arguments : DecidableEq arguments]
  [some_result : Inhabited result]
  [same_result : DecidableEq result]
  [some_whole : Inhabited whole]
  /-- The values around it that a function in the text reads. -/
  holds : Type := Unit
  [some_holds : Inhabited holds]
  [same_holds : DecidableEq holds]
attribute [instance] Signature.some_arguments Signature.same_arguments Signature.some_result Signature.same_result
  Signature.some_whole Signature.some_holds Signature.same_holds

/-- A function that is handed to the world: which one it is, and the values that it takes with it. -/
structure Handed (H : Type) where
  name : String
  holds : H
  deriving Inhabited, DecidableEq

/-- A declared function takes nothing with it. -/
def handed (name : String) : Handed Unit := { name, holds := () }

end Gab'
