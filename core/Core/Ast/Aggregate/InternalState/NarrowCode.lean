module

public import Core.Ast.Tree.Statement
public import Core.Ast.Semantik.Runtime.ExpressionCode

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

def narrowFailureCode : NarrowFailure result scope → Fragment
  | .void _ => .einzel .rueckVoid
  | .value (expected := expected) _ payload _ =>
    (expr 0 payload).anhaengen (.einzel (.zurueck 0 expected))

def signedLiteral (slot : Nat) : Int → Befehl
  | .ofNat value => .literal slot value
  | .negSucc magnitude => .negativ slot (magnitude + 1)

def narrowTest (source : Nat) (lower upper : Int) (failureLength : Nat) : List Befehl :=
  [.lesen 2 source, signedLiteral 1 lower, .vergleichen .le 1, .springeWenn 1 false 5,
    signedLiteral 1 upper, .vergleichen .lt 1, .springeWenn 1 true 2, .springe (failureLength + 1)]

theorem narrowTest_all (P : Befehl → Prop) (read : P (.lesen 2 source))
    (lowerBound : P (signedLiteral 1 lower)) (upperBound : P (signedLiteral 1 upper))
    (lowCompare : P (.vergleichen .le 1)) (highCompare : P (.vergleichen .lt 1))
    (lowJump : P (.springeWenn 1 false 5)) (highJump : P (.springeWenn 1 true 2))
    (skip : P (.springe (failureLength + 1))) :
    ∀ b ∈ narrowTest source lower upper failureLength, P b := by
  intro b member
  simp only [narrowTest, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem narrowComparisons_iff (value : Zahl lo hi) (lower upper : Int) :
    (Compare.le.eval lower value.wert = true ∧ Compare.lt.eval upper value.wert = false) ↔
      (max lo lower ≤ value.wert ∧ value.wert ≤ min hi upper) := by
  simp only [Compare.eval, decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.max_le, Int.le_min]
  exact ⟨fun checked => ⟨⟨value.unten, checked.1⟩, value.oben, checked.2⟩,
    fun narrowed => ⟨narrowed.1.2, narrowed.2.2⟩⟩

/-- Slot 2 keeps the original snapshot through both comparisons, which overwrite slot 1.
    Both failed comparisons enter the same written return in the original scope. -/
def narrowCode (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : Fragment :=
  let fallback := narrowFailureCode failure
  let test := { Fragment.leer with code := narrowTest source.index lower upper fallback.code.length }
  (test.anhaengen fallback).anhaengen (.einzel (.bindeWert 2 (narrowBinding source lower upper).type false))

end Gabbro.Core.Ast.Semantik
