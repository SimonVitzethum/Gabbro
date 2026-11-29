/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielGutProgramm.lean
  Subject:   Program-wide safe jump targets: in the code of a whole unit every
             target is either the end of an expression span or sits right after
             a command that no expression emits. No definition, model or pinned
             statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.Cut.SprungzielGutSegmente
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem gut_nil : schnittZielGut [] := schnittZielGut.nil

private theorem gut_ohneZiel (b : Befehl) (h : schnittSprungZiele b 0 = []) :
    schnittZielGut [b] := schnittZielGut.ohneZiel b h

private theorem gut_append {a b : List Befehl}
    (haB : schnittZieleBeschraenkt a) (ha : schnittZielGut a)
    (hbB : schnittZieleBeschraenkt b) (hb : schnittZielGut b) : schnittZielGut (a ++ b) :=
  schnittZielGut.append haB ha hbB hb

private theorem gut_args (slot : Nat) (args : List (TypedExpr scope)) :
    schnittZielGut (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact gut_nil
  | cons arg args ih =>
      simp only [argsCode, Fragment.anhaengen]
      exact gut_append (ziele_ausdruck slot arg.2) (gut_ausdruck slot arg.2)
        (by induction args generalizing slot with
           | nil => exact ziele_nil
           | cons a t ih2 => simp only [argsCode, Fragment.anhaengen];
               exact schnittZieleBeschraenkt.append (ziele_ausdruck slot a.2) (ih2 (slot+1)))
        ih

end Gabbro.Core.Ast.InternalState
