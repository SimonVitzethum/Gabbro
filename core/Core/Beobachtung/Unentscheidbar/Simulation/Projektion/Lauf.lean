module

public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Sqrt

public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Instruction lookup after the search exit depends only on the selection code. -/
theorem sqrtSelectionAt (ein frei : Nat) (selection : List Befehl) (offset : Nat) :
    (sqrtPrefix ein frei ++ selection)[25 + offset]? = selection[offset]? := by
  have h : (sqrtPrefix ein frei).length ≤ 25 + offset := by
    rw [sqrtPrefixLaenge]
    exact Nat.le_add_right 25 offset
  rw [List.getElem?_append_right h, sqrtPrefixLaenge, Nat.add_sub_cancel_left]

/-- Compose runs without reducing the step function or the intermediate state. -/
theorem laufFolge {α : Type*} {f : α → α} {start middle finish : α} {first next : Nat}
    (hfirst : (f^[first]) start = middle) (hnext : (f^[next]) middle = finish) :
    (f^[next + first]) start = finish :=
  (Function.iterate_add_apply f next first start).trans
    ((congrArg (f^[next]) hfirst).trans hnext)

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer
