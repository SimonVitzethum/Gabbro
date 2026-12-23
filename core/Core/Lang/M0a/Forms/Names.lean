module

public import Core.Trusted.Decl.Ast

/-
  Numbers and the names of the registers in a core text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The last digit of a number. -/
def digit (n : Nat) : Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][n % 10]'(Nat.mod_lt _ (Nat.succ_pos 9))

/-- A number in decimal, without leading zeros. -/
def decimal (n : Nat) : List Char := if n < 10 then [digit n] else decimal (n / 10) ++ [digit n]
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (Nat.succ_pos 9) (Nat.not_lt.mp ‹_›))
    (Nat.lt_add_left 8 Nat.one_lt_two)

/-- The name of register `n`. -/
def regName (n : Nat) : List Char := 'r' :: decimal n

/-- The number of the register with this name. -/
def regOf : List Char → Option Nat
  | 'r' :: w => natWord w
  | _ => none

/-- The number of the register an operand names. -/
def regOfOperand : Operand → Option Nat
  | .name w => regOf w
  | .num _ => none

end Gabbro.Core.Lang.M0a
