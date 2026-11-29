/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/DivisionNonzero.lean
  Subject:   The elaborated divisor type excludes zero, so a source division writes
             a typed result instead of an absent one (brief B2). No definition,
             model or pinned statement changes.
 -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.ExpressionOperands
public import Core.Ast.Tree.Root
public import Core.Ast.Semantik.Arithmetik

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A division whose divisor package carries the source `Divisor` evidence always
    writes a typed value; its result slot is never left absent. -/
theorem teilen_auswerten_present {left : Nat} {frame : Rahmen} {a b : Ganzzahl}
    (ha : frame.zahl left = some a) (hb : frame.zahl (left + 1) = some b)
    (nonzero : Divisor b.lo b.hi) :
    ∃ value, (Befehl.auswerten (.teilen left) frame).temp left = some value := by
  simp only [Befehl.auswerten, Rahmen.schreibe, ha, hb, bind, Option.bind_some,
    pure, Option.pure_def, Function.update_self]
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    exact (h nonzero).elim

/-- The elaborated right operand of a source division is typed with the range whose
    `Divisor` evidence is the command's guard, hence the result slot is present. -/
theorem div_divisor_auswerten_present {scope : Scope} {lo₁ hi₁ lo₂ hi₂ : Int}
    (left : Expr scope (.int lo₁ hi₁)) (right : Expr scope (.int lo₂ hi₂))
    (nonzero : Divisor lo₂ hi₂) (slot : Nat) (frame : Rahmen)
    {a : Zahl lo₁ hi₁} {b : Zahl lo₂ hi₂}
    (hleft : frame.zahl slot = some ⟨lo₁, hi₁, a⟩)
    (hright : frame.zahl (slot + 1) = some ⟨lo₂, hi₂, b⟩) :
    ∃ value, (Befehl.auswerten (.teilen slot) frame).temp slot = some value := by
  exact teilen_auswerten_present hleft hright nonzero

end Gabbro.Core.Ast.InternalState
