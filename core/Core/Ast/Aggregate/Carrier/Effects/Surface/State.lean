module

public import Core.Ast.Aggregate.Carrier.Effects.Surface.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.SurfaceEffect

open Gabbro.Core.Text Katalog

/-- The arrival scope of an effect clause: the places, effect groups and owner
    marks that a checker may name. Names are raw text so that resolution is a
    boolean position lookup, never an allocation or an address. -/
structure SurfaceEffectScope where
  places : List RawText := []
  groups : List RawText := []
  marks : List RawText := []

/-- The nearest position of a place in the arrival scope. -/
def SurfaceEffectScope.place (scope : SurfaceEffectScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val scope.places

/-- The nearest position of an effect group in the arrival scope. -/
def SurfaceEffectScope.group (scope : SurfaceEffectScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val scope.groups

/-- The nearest position of an owner mark in the arrival scope. -/
def SurfaceEffectScope.mark (scope : SurfaceEffectScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val scope.marks

/-- The checker duty of an admitted occurrence. The duty records only a
    position and, for a lock, its sharing mode; it never records a machine
    address or a runtime value. -/
inductive SurfaceEffectDuty where
  | readPlace (place : Nat)
  | writePlace (place : Nat)
  | holdLock (place : Nat) (shared : Bool)
  | interruptMask (name : Nat)
  | allocate (region : Nat)
  | takeAuthority (place : Nat)
  | publish (place : Nat)
  | loop
  | noEffect
  | effectParameter (group : Nat)
  | instanceEffects (group : Nat)
  | loanMark (mark : Nat)
  | moveMark (mark : Nat)
  | mintMark (mark : Nat)
  deriving DecidableEq

/-- The independent specification of a correct duty for a written occurrence.
    This reads the tree and the scope directly; it does not mention the resolver. -/
def SurfaceEffectDuty.correct (tree : SEffektTree form) (scope : SurfaceEffectScope)
    (duty : SurfaceEffectDuty) : Prop :=
  match tree, duty with
  | .reads place, .readPlace i => scope.place place = some i
  | .writes place, .writePlace i => scope.place place = some i
  | .locks place shared, .holdLock i sh => scope.place place = some i ∧ sh = shared
  | .masks name, .interruptMask i => scope.place name = some i
  | .allocs region, .allocate i => scope.place region = some i
  | .takes place, .takeAuthority i => scope.place place = some i
  | .posts place, .publish i => scope.place place = some i
  | .loops, .loop => True
  | .pure, .noEffect => True
  | .param name, .effectParameter i => scope.group name = some i
  | .instanceEffects name, .instanceEffects i => scope.group name = some i
  | .borrows mark, .loanMark i => scope.mark mark = some i
  | .moves mark, .moveMark i => scope.mark mark = some i
  | .mints mark, .mintMark i => scope.mark mark = some i
  | _, _ => False

end Gabbro.Core.Ast.SurfaceEffect
