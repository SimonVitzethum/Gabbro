module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.SchleifenFreiUnit

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Only a function declaration contributes profiled loop code to a unit; every
    other declaration is a straight-line reservation. -/
def freieSchleifenDecl (pc : Nat) (tree : Decl before after) : Prop :=
  match tree with
  | .function _ _ _ _ _ measure body _ _ _ _ =>
      freieSchleifenBraced (pc + 1 + (measurePrologue measure).code.length) [] body
  | _ => True

def freieSchleifenUnitBody (pc : Nat) : UnitBody before after → Prop
  | .done => True
  | .step first rest =>
      freieSchleifenDecl pc first ∧
      freieSchleifenUnitBody (pc + (decl first).code.length) rest

theorem freieSchleifenDecl_of_start (pc : Nat) (tree : Decl before after) :
    freieSchleifenDecl pc tree := by
  cases tree with
  | function _ _ _ _ _ measure body _ _ _ _ =>
      dsimp only [freieSchleifenDecl]
      exact freieSchleifenBraced_unit (pc + 1) (measurePrologue measure).code.length body
  | _ => trivial

theorem freieSchleifenUnitBody_of_start (pc : Nat) (tree : UnitBody before after) :
    freieSchleifenUnitBody pc tree :=
  match tree with
  | .done => True.intro
  | .step first rest =>
      ⟨freieSchleifenDecl_of_start pc first,
        freieSchleifenUnitBody_of_start (pc + (decl first).code.length) rest⟩
termination_by structural tree

/-- Every loop statement of a unit inherits only pass keys from enclosing loops,
    and every inherited key precedes the loop's own test. No premise is needed:
    the walk starts at a function return row, which carries an empty pass list. -/
theorem schleifenStart_paesse_fresh_unit (u : Ast.Unit) :
    freieSchleifenUnitBody 0 u.2 :=
  freieSchleifenUnitBody_of_start 0 u.2

/-- The pass condition of the loop setup debit: once the inherited keys of a
    reserved row are among the tracked loop tests, their freshness follows. -/
theorem schleifenStart_paesse_fresh_ausKeys {row : KostenRestZeile} {keys : List Nat} {test : Nat}
    (proj : ∀ p ∈ row.paesse, p.1 ∈ keys) (fresh : ∀ p ∈ keys, p ≠ test) :
    ∀ p ∈ row.paesse, p.1 ≠ test := by
  intro p mem
  exact fresh p.1 (proj p mem)

end Gabbro.Core.Beobachtung
