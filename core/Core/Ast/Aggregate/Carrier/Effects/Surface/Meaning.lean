module

public import Core.Ast.Aggregate.Carrier.Effects.Surface.State

@[expose] public section

namespace Gabbro.Core.Ast.SurfaceEffect

open Gabbro.Core.Text Katalog

/-- Resolution turns a written occurrence into the checker duty it contributes.
    A name that is absent from the arrival scope is refused; the plain forms are
    admitted without a name. Resolution is total on the surface tree. -/
def resolveSurfaceEffect (scope : SurfaceEffectScope) :
    SEffektTree form → Option SurfaceEffectDuty
  | .reads place => (scope.place place).map SurfaceEffectDuty.readPlace
  | .writes place => (scope.place place).map SurfaceEffectDuty.writePlace
  | .locks place shared =>
      (scope.place place).map (fun i => SurfaceEffectDuty.holdLock i shared)
  | .masks name => (scope.place name).map SurfaceEffectDuty.interruptMask
  | .allocs region => (scope.place region).map SurfaceEffectDuty.allocate
  | .takes place => (scope.place place).map SurfaceEffectDuty.takeAuthority
  | .posts place => (scope.place place).map SurfaceEffectDuty.publish
  | .loops => some SurfaceEffectDuty.loop
  | .pure => some SurfaceEffectDuty.noEffect
  | .param name => (scope.group name).map SurfaceEffectDuty.effectParameter
  | .instanceEffects name => (scope.group name).map SurfaceEffectDuty.instanceEffects
  | .borrows mark => (scope.mark mark).map SurfaceEffectDuty.loanMark
  | .moves mark => (scope.mark mark).map SurfaceEffectDuty.moveMark
  | .mints mark => (scope.mark mark).map SurfaceEffectDuty.mintMark

/-- The written spelling that a resolved duty must report. Plain forms report
    no name; every other form reports exactly the name written at the tree. -/
def SEffektTree.writtenName : SEffektTree form → Option RawText
  | .reads place => some place.val
  | .writes place => some place.val
  | .locks place _ => some place.val
  | .masks name => some name.val
  | .allocs region => some region.val
  | .takes place => some place.val
  | .posts place => some place.val
  | .loops => none
  | .pure => none
  | .param name => some name.val
  | .instanceEffects name => some name.val
  | .borrows mark => some mark.val
  | .moves mark => some mark.val
  | .mints mark => some mark.val

end Gabbro.Core.Ast.SurfaceEffect
